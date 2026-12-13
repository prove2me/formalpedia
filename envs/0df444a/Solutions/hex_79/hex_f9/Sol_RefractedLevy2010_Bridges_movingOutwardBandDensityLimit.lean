-- Prove2me | solution 1 for RefractedLevy2010.Bridges.movingOutwardBandDensityLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:56:57.726862+00:00
-- url     : https://prove2.me/submissions/22c8601e-a448-4479-93db-0578633b12db

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_43.hex_e7.Thm_RefractedLevy2010_Bridges_refractedMovingKernelLimit
import Theorems.hex_99.hex_f4.Thm_RefractedLevy2010_Bridges_refractedKernelTranslation
import Theorems.hex_81.hex_47.Thm_RefractedLevy2010_Bridges_refractedKernelBandShape

open MeasureTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b a x q : ℝ) (hδ : Standing X δ) (hq : 0≤q) (hUBV : ¬ X.BoundedVariation)
    (ha : 0<a) (hb : 0≤b) (hba : b≤a) (hx : 0≤x) (hxa : x≤a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (hWc : Continuous W) (hVc : Continuous V) (hWm : Monotone W) (hVm : Monotone V)
    (hWn : ∀ t,0≤W t) (hVn : ∀ t,0≤V t)
    (hD : ∀ L ≥ (0:ℝ),IntegrableOn (deriv W) (Ioc 0 L))
    (hWa : 0<W a)
    (e : ℕ → ℝ) (he : ∀ n,0<e n) (heL : Tendsto e atTop (𝓝 0)) :
    let fn (n : ℕ) (y : ℝ) := bandDensity W V δ (b+e n) (a+2*e n) (x+e n) (y+e n)
    (∀ y,Tendsto (fun n => fn n y) atTop (𝓝 (bandDensity W V δ b a x y))) ∧
    ∃ C : ℝ,0≤C ∧ ∀ᶠ n in atTop,∀ y,fn n y≤C := by
  intro fn
  let A (n : ℕ) := a+e n
  let R (n : ℕ) := w W V δ b x (-e n)/w W V δ b (A n) (-e n)
  let R₀ := w W V δ b x 0 / w W V δ b a 0
  have hA : Tendsto A atTop (𝓝 a) := by simpa only [A,add_zero] using tendsto_const_nhds.add heL
  have hE : Tendsto (fun n => -e n) atTop (𝓝 0) := by simpa only [neg_zero] using heL.neg
  have hE' : ∀ᶠ n in atTop,-e n≤b := .of_forall fun n => (neg_nonpos.mpr (he n).le).trans hb
  have hW0 : ∀ t,0≤deriv W t := fun _ => hWm.deriv_nonneg
  have hca (p : ℕ → ℝ) (z : ℝ) (hp : Tendsto p atTop (𝓝 z)) :
      Tendsto (fun n => w W V δ b (p n) (-e n)) atTop (𝓝 (w W V δ b z 0)) :=
    Bridges.refractedMovingKernelLimit W V δ b z 0 p (fun n => -e n) hp hE hb hE'
      hWc hVc hV.1 hVn hVm hD hW0
  have hwA : 0 < w W V δ b a 0 := by
    have hI := intervalIntegral.integral_nonneg (μ := volume) hba (fun z _ => mul_nonneg (hVn (a-z)) (hW0 (z-0)))
    simpa only [w,sub_zero] using
      hWa.trans_le (le_add_of_nonneg_right (mul_nonneg hδ.1.le hI))
  have hRatio : Tendsto R atTop (𝓝 R₀) :=
    (hca (fun _ => x) x tendsto_const_nhds).div (hca A a hA) hwA.ne'
  have hk (y : ℝ) : Tendsto (fun n => kernel W V δ b (A n) y) atTop (𝓝 (kernel W V δ b a y)) := by
    by_cases hy : b≤y
    · simpa only [kernel,if_pos hy,Function.comp_def] using hVc.continuousAt.tendsto.comp (hA.sub_const y)
    · simp only [kernel,if_neg hy]
      exact Bridges.refractedMovingKernelLimit W V δ b a y A (fun _ => y) hA tendsto_const_nhds
        (le_of_not_ge hy) (.of_forall fun _ => le_of_not_ge hy) hWc hVc hV.1 hVn hVm hD hW0
  have hEq (n : ℕ) (y : ℝ) :
      fn n y = if -e n ≤ y ∧ y≤A n then
        R n*kernel W V δ b (A n) y-kernel W V δ b x y else 0 := by
    have h₁ := (Bridges.refractedKernelTranslation W V δ b x (-e n) (e n)).1
    have h₂ := (Bridges.refractedKernelTranslation W V δ b (A n) (-e n) (e n)).1
    have h₃ := (Bridges.refractedKernelTranslation W V δ b x y (e n)).2
    have h₄ := (Bridges.refractedKernelTranslation W V δ b (A n) y (e n)).2
    rw [neg_add_cancel] at h₁ h₂
    have hAs : A n+e n=a+2*e n := by dsimp [A]; ring
    rw [hAs] at h₂ h₄
    have he₁ : (0≤y+e n ↔ -e n≤y) := ⟨fun H => by linarith,fun H => by linarith⟩
    have he₂ : (y+e n≤a+2*e n ↔ y≤A n) := by dsimp [A]; constructor <;> intro H <;> linarith
    simp only [fn,bandDensity,he₁,he₂,h₁,h₂,h₃,h₄,R]
  constructor
  · intro y
    by_cases hy : 0≤y ∧ y≤a
    · have H (n : ℕ) : -e n≤y ∧ y≤A n := by
        exact ⟨(neg_nonpos.mpr (he n).le).trans hy.1,hy.2.trans (le_add_of_nonneg_right (he n).le)⟩
      simp_rw [bandDensity,if_pos hy,hEq,if_pos (H _)]
      exact (hRatio.mul (hk y)).sub tendsto_const_nhds
    · rw [bandDensity,if_neg hy]
      refine tendsto_const_nhds.congr' ?_
      by_cases h : y<0
      · filter_upwards [(tendsto_order.mp hE).1 y h] with n hn
        simp [hEq,hn.not_ge]
      · have h' : a<y := lt_of_not_ge (fun H => hy ⟨le_of_not_gt h,H⟩)
        filter_upwards [(tendsto_order.mp hA).2 y h'] with n hn
        simp [hEq,hn.not_ge]
  let K := a+2
  let M := W K+(1+δ*W K)*V K
  let C := (|R₀|+1)*M
  have hM : 0≤M := add_nonneg (hWn K) (mul_nonneg
    (add_nonneg zero_le_one (mul_nonneg hδ.1.le (hWn K))) (hVn K))
  refine ⟨C,mul_nonneg (by positivity) hM,?_⟩
  filter_upwards [(tendsto_order.mp heL).2 1 zero_lt_one,
    (tendsto_order.mp hRatio.abs).2 (|R₀|+1) (by linarith)] with n he1 hRn y
  by_cases hy : 0≤y+e n ∧ y+e n≤a+2*e n
  · have hXno : ¬ (X.BoundedVariation ∧ X.drift≤0) := fun H => hUBV H.1
    have hN := Bridges.refractedKernelBandShape X hXno q δ (b+e n) (a+2*e n) (a+2*e n)
      hq hδ.1.le (by linarith [he n]) (by linarith [he n]) le_rfl W V hW hV
    obtain ⟨hP,hB⟩ := hN.2.2.1 _ hy
    have hNX := Bridges.refractedKernelBandShape X hXno q δ (b+e n) (x+e n) (a+2*e n)
      hq hδ.1.le (by linarith [he n]) (by linarith [he n]) (by linarith [he n])
      W V hW hV
    have hPX := (hNX.2.2.1 _ hy).1
    have hKa : a+2*e n≤K := by dsimp [K]; linarith
    have hBW := hWm hKa
    have hBV := hVm hKa
    have hMK : W (a+2*e n)+(1+δ*W (a+2*e n))*V (a+2*e n)≤M := by
      apply add_le_add hBW
      apply mul_le_mul _ hBV (hVn _) (add_nonneg zero_le_one (mul_nonneg hδ.1.le (hWn K)))
      exact add_le_add_right (mul_le_mul_of_nonneg_left hBW hδ.1.le) _
    have hre : R n = w W V δ (b+e n) (x+e n) 0/w W V δ (b+e n) (a+2*e n) 0 := by
      have H₁ := (Bridges.refractedKernelTranslation W V δ b x (-e n) (e n)).1
      have H₂ := (Bridges.refractedKernelTranslation W V δ b (A n) (-e n) (e n)).1
      rw [neg_add_cancel] at H₁ H₂
      have H₃ : A n+e n=a+2*e n := by dsimp [A]; ring
      rw [H₃] at H₂
      dsimp only [R]
      rw [H₁,H₂]
    change bandDensity W V δ (b+e n) (a+2*e n) (x+e n) (y+e n)≤C
    rw [bandDensity,if_pos hy,← hre]
    exact (sub_le_self _ hPX).trans (mul_le_mul ((le_abs_self (R n)).trans hRn.le)
      (hB.trans hMK) hP (by positivity))
  · change bandDensity W V δ (b+e n) (a+2*e n) (x+e n) (y+e n)≤C
    rw [bandDensity,if_neg hy]
    exact mul_nonneg (by positivity) hM
