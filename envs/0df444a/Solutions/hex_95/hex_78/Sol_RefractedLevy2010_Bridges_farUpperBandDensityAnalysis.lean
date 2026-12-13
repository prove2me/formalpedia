-- Prove2me | solution 1 for RefractedLevy2010.Bridges.farUpperBandDensityAnalysis
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:37:11.182206+00:00
-- url     : https://prove2.me/submissions/95127acd-a109-435e-b8df-2e82fb57e2cb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_33.hex_9b.Thm_RefractedLevy2010_Bridges_translateTailLaplace
import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_aa.hex_10.Thm_RefractedLevy2010_Bridges_rootTiltScalesAndTails
import Theorems.hex_fb.hex_85.Thm_RefractedLevy2010_Bridges_farUpperRefractedKernel
import Theorems.hex_cc.hex_f9.Thm_RefractedLevy2010_Bridges_farUpperKernelBound
import Theorems.hex_c5.hex_25.Thm_RefractedLevy2010_Bridges_shiftedDerivativeTailUniform
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift
import Theorems.hex_8b.hex_8d.Thm_RefractedLevy2010_Bridges_tiltedScaleRatios
import Theorems.hex_7c.hex_2b.Thm_RefractedLevy2010_Bridges_differentRootScaleQuotient
import Theorems.hex_46.hex_a6.Thm_RefractedLevy2010_Bridges_refractedKernelNonnegative
import Theorems.hex_81.hex_47.Thm_RefractedLevy2010_Bridges_refractedKernelBandShape

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 950000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x q : ℝ) (hδ : Standing X δ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (p r : ℝ) (hp : IsRoot X.ψ q p) (hr : IsRoot (fun θ => X.ψ θ-δ*θ) q r) :
    (∀ y, Tendsto (fun a : ℝ => bandDensity W V δ b a x y) atTop (𝓝 (downDensity W V δ b r x y))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ a in atTop, ∀ y, bandDensity W V δ b a x y ≤ C := by
  obtain ⟨hp0,hpr,hMW,hMV,hD0,hD,C,D,hC,hD',hLC,hLD⟩ :=
    Bridges.rootTiltScalesAndTails X δ b q hδ hb hq W V hW hV p r hp hr
  have hr0 := hp0.trans hpr
  obtain ⟨hWm,hWmon,hWn⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  obtain ⟨hVm,hVmon,hVn⟩ := Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  have hXI : ¬ (X.BoundedVariation ∧ X.drift ≤ 0) := fun H => (hδ.1.trans (hδ.2 H.1)).not_ge H.2
  obtain ⟨Y,_,hσ,hν,hψ,hdrift⟩ := Bridges.subtractDeterministicDrift X δ
  have hYI : ¬ (Y.BoundedVariation ∧ Y.drift ≤ 0) := fun H => by
    have hBV : X.BoundedVariation := by
      simpa only [SpectrallyNegativeLevy.BoundedVariation,hσ,hν] using H.1
    have hd : 0 < Y.drift := by rw [hdrift]; exact sub_pos.mpr (hδ.2 hBV)
    exact hd.not_ge H.2
  have hVY : IsScaleFunction Y q V := by
    refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
    intro θ hθ H
    simpa only [hψ,neg_mul] using hV.2.2.2.2 θ hθ (by simpa only [hψ] using H)
  have hWpos := Bridges.scalePositiveOnInterior X hXI q hq.le W hW
  have hVpos := Bridges.scalePositiveOnInterior Y hYI q hq.le V hVY
  have hDeriv (y : ℝ) (hyb : y ≤ b) : IntegrableOn (fun z => Real.exp (-r*z)*deriv W (z-y)) (Ioi b) := by
    have hIc := hD0.mono_set (Ioi_subset_Ioi (show 0 ≤ -y+b from by linarith))
    have hi := (Bridges.translateTailLaplace (deriv W) r (-y) b hIc).1
    simpa only [sub_eq_add_neg,add_comm] using hi
  obtain ⟨hw,hk⟩ := Bridges.farUpperRefractedKernel W V δ b p r C D hb hpr hC hD'
    hWmon hVm hV.1 hVn hVpos hWpos hLC hLD hMW hMV hDeriv
  let N := tailLaplace (deriv W) r b
  let d := δ*N
  have hd : 0 < d := mul_pos hδ.1 hD
  have hDen : Tendsto (fun a : ℝ => w W V δ b a 0/V a) atTop (𝓝 d) :=
    by simpa only [sub_zero] using hw 0 hb
  have hDiv (y : ℝ) : Tendsto (fun a : ℝ => kernel W V δ b a y / w W V δ b a 0) atTop
      (𝓝 ((if b ≤ y then Real.exp (-r*y) else δ*tailLaplace (fun z => deriv W (z-y)) r b)/d)) := by
    refine ((hk y).div hDen hd.ne').congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    change (kernel W V δ b a y/V a)/(w W V δ b a 0/V a) = _
    exact div_div_div_cancel_right₀ (hVpos a ha).ne' _ _
  have hWx : 0 ≤ w W V δ b x 0 := by
    by_cases hxb : x ≤ b
    · have hh := (Bridges.refractedKernelBandShape X hXI q δ b x x hq.le hδ.1.le hb hx le_rfl W V hW hV).2.2.2
      rw [hh 0 ⟨le_rfl,hb⟩ hxb,sub_zero]
      exact hWn x
    · have hbx := le_of_not_ge hxb
      exact add_nonneg (hWn _) (mul_nonneg hδ.1.le (intervalIntegral.integral_nonneg hbx
        (fun _ _ => mul_nonneg (hVn _) hWmon.deriv_nonneg)))
  constructor
  · intro y
    by_cases hy : 0 ≤ y
    · have hT := ((hDiv y).const_mul (w W V δ b x 0)).sub_const (kernel W V δ b x y)
      have hF : Tendsto (fun a : ℝ => bandDensity W V δ b a x y) atTop
          (𝓝 (w W V δ b x 0*((if b ≤ y then Real.exp (-r*y)
            else δ*tailLaplace (fun z => deriv W (z-y)) r b)/d)-kernel W V δ b x y)) := by
        refine hT.congr' ?_
        filter_upwards [eventually_ge_atTop y] with a ha
        rw [bandDensity,if_pos ⟨hy,ha⟩]
        ring
      have hEq : w W V δ b x 0*((if b ≤ y then Real.exp (-r*y)
            else δ*tailLaplace (fun z => deriv W (z-y)) r b)/d)-kernel W V δ b x y =
            downDensity W V δ b r x y := by
        rw [downDensity,if_pos hy]
        by_cases hyb : b ≤ y
        · simp only [if_pos hyb,d,N]
          ring
        · simp only [if_neg hyb,d,N]
          field_simp [hD.ne',hδ.1.ne']
      exact hEq ▸ hF
    · simp [bandDensity,downDensity,hy]
  · let K := 1+δ*tailLaplace (deriv W) r 0
    have hK : 0 ≤ K := by
      dsimp [K]
      exact add_nonneg zero_le_one (mul_nonneg hδ.1.le (integral_nonneg fun _ =>
        mul_nonneg (Real.exp_pos _).le hWmon.deriv_nonneg))
    let B := w W V δ b x 0*(K/(d/2))
    have hB : 0 ≤ B := mul_nonneg hWx (div_nonneg hK (by positivity))
    have hQ := Bridges.differentRootScaleQuotient W V p r C D hpr hD' hLC hLD
    have hRb := (Bridges.tiltedScaleRatios W p C hC hLC hMW).2
    have hSb := (Bridges.tiltedScaleRatios V r D hD' hLD hMV).2
    refine ⟨B,hB,?_⟩
    filter_upwards [(tendsto_order.mp hDen).1 (d/2) (by linarith),
      (tendsto_order.mp hQ).2 (1 : ℝ) zero_lt_one,eventually_ge_atTop b,eventually_gt_atTop (0 : ℝ)]
      with a hDen' hQ' hba ha
    intro y
    by_cases hy : 0 ≤ y ∧ y ≤ a
    · rw [bandDensity,if_pos hy]
      have hK' := Bridges.farUpperKernelBound W V δ b p r a hδ.1.le hb hba hp0.le hr0.le
        (hWpos a ha) (hVpos a ha) hWmon hVm hVn hD0
        (fun z hz => hRb a z hz (hWpos a ha)) (fun z hz => hSb a z hz (hVpos a ha)) hQ'.le y hy.1
      have hKx := Bridges.refractedKernelNonnegative W V δ b x y hδ.1.le hWmon hWn hVn hV.1
      refine (sub_le_self _ hKx).trans ?_
      have eq : w W V δ b x 0 / w W V δ b a 0 * kernel W V δ b a y =
          w W V δ b x 0 * ((kernel W V δ b a y/V a)/(w W V δ b a 0/V a)) := by
        rw [div_div_div_cancel_right₀ (hVpos a ha).ne']; ring
      rw [eq]
      apply mul_le_mul_of_nonneg_left _ hWx
      exact (div_le_div_of_nonneg_right hK' (by linarith : 0 ≤ w W V δ b a 0/V a)).trans
        (div_le_div_of_nonneg_left hK (by positivity) hDen'.le)
    · rw [bandDensity,if_neg hy]
      exact hB
