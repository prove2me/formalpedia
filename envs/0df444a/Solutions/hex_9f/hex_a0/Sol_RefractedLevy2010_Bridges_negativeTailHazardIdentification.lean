-- Prove2me | solution 1 for RefractedLevy2010.Bridges.negativeTailHazardIdentification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:44:00.560143+00:00
-- url     : https://prove2.me/submissions/d284a1a4-57f3-4ed3-a78c-de37bd07a5b1

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_1d.hex_41.Thm_RefractedLevy2010_Bridges_positiveScaleZLaplace
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula
import Theorems.hex_b7.hex_0b.Thm_RefractedLevy2010_Bridges_negativeTailExponentDifference
import Theorems.hex_3b.hex_fb.Thm_RefractedLevy2010_Bridges_negativeTailScaleKernelLaplace
import Theorems.hex_6a.hex_63.Thm_RefractedLevy2010_Bridges_negativeTailHazardLocalContinuity

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬(X.BoundedVariation ∧ X.drift≤0)) (q r B : ℝ) (hq : 0≤q) (hr : 0<r)
    (hRay : ∀ θ>B,q<X.ψ θ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hLip : ∀ a b,0<a → a≤b → ∃ K : ℝ≥0,LipschitzOnWith K W (Icc a b))
    (hD : ContinuousOn (fun x => (X.σ^2/2)*deriv W x) (Ioi 0))
    (h0 : (X.σ^2/2)*W 0=0) :
    let H (x : ℝ) := ∫ y in Ioi (0:ℝ),(Real.exp (-r*y)*W x-W (x-y))*(X.ν (Iio (-y))).toReal
    ∀ x>0, H x = Z W q x - (X.ψ r/r-X.σ^2/2*r)*W x-(X.σ^2/2)*deriv W x := by
  intro H
  let ν := X.ν
  let A (y : ℝ) := (ν (Iio (-y))).toReal
  let k := X.σ^2/2
  let a := X.ψ r/r-k*r
  let G (x : ℝ) := Z W q x-a*W x-k*deriv W x
  have hν : IsLevyMeasure ν :=
    ⟨measure_mono_null (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl)) X.ν_Ici,X.ν_integrable⟩
  letI := hν.sigmaFinite
  obtain ⟨hWm,hMon,hWn⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  have hmA : Measurable A := by
    let Q := {p : ℝ × ℝ | p.2 < -p.1}.indicator (fun _ => (1:ℝ≥0∞))
    have hQ : Measurable Q := measurable_const.indicator (measurableSet_lt measurable_snd measurable_fst.neg)
    have he (y : ℝ) : (∫⁻ z,Q (y,z) ∂ν)=ν (Iio (-y)) := by
      change (∫⁻ z,(Iio (-y)).indicator (fun _ => (1:ℝ≥0∞)) z ∂ν)=_
      rw [lintegral_indicator measurableSet_Iio,setLIntegral_const,one_mul]
    dsimp only [A]
    simp_rw [← he]
    exact hQ.lintegral_prod_right'.ennreal_toReal
  have hWc : ContinuousOn W (Ioi 0) := hW.2.2.1.mono Ioi_subset_Ici_self
  obtain ⟨_,hHC⟩ := Bridges.negativeTailHazardLocalContinuity W A r hr hWm hmA hWn
    (fun _ => ENNReal.toReal_nonneg) hW.1 hMon hWc hLip
    (Bridges.negativeTailExponentDifference X r (r+1) hr (by linarith)).1
  have hLoc (a : ℝ) (ha : 0<a) : IntegrableOn W (Ioc 0 a) := by
    have H : IntegrableOn W (Icc 0 a) := (hW.2.2.1.mono (by intro y hy; exact hy.1 : Icc (0:ℝ) a ⊆ Ici 0)).integrableOn_Icc
    exact H.mono_set Ioc_subset_Icc_self
  have hZc : ContinuousOn (Z W q) (Ioi 0) := by
    have hI (a b : ℝ) : IntervalIntegrable W volume a b := hMon.intervalIntegrable
    have hL := intervalIntegral.continuous_primitive hI 0
    exact (continuous_const.add (continuous_const.mul hL)).continuousOn
  have hGc : ContinuousOn G (Ioi 0) := (hZc.sub (continuousOn_const.mul hWc)).sub hD
  have Huniq : ∀ x>0,H x=G x := by
    apply continuousOn_Ioi_eq_of_laplace_eq_signed H G (max B r) hHC hGc
    intro θ hθ
    have hθr : r<θ := (le_max_right B r).trans_lt hθ
    have hθ₀ : 0<θ := hr.trans hθr
    have hψ : q<X.ψ θ := hRay θ ((le_max_left B r).trans_lt hθ)
    have hL : IntegrableOn (fun z => Real.exp (-θ*z)*W z) (Ioi 0) := by
      simpa only [neg_mul] using (hW.2.2.2.2 θ hθ₀.le hψ).1
    obtain ⟨hI₁,_⟩ := Bridges.negativeTailExponentDifference X r (r+θ) hr (by linarith)
    obtain ⟨hI₂,_⟩ := Bridges.negativeTailExponentDifference X θ (r+θ) hθ₀ (by linarith)
    obtain ⟨hHI,hHL⟩ := Bridges.negativeTailScaleKernelLaplace W A hWm hmA hWn
      (fun _ => ENNReal.toReal_nonneg) hW.1 hMon r θ hr hθ₀ hL hI₁
      (by simpa only [add_comm θ r] using hI₂)
    obtain ⟨hZI,hZL⟩ := Bridges.positiveScaleZLaplace W hWm hWn hLoc q θ hθ₀ hL
    obtain ⟨hDI,hDL⟩ := Bridges.scaleDerivativeTailFormula X hX q hq W hW 0 θ le_rfl hθ₀ hL
    have hWH : tailLaplace W θ 0=(X.ψ θ-q)⁻¹ := by
      simpa only [tailLaplace,neg_mul] using (hW.2.2.2.2 θ hθ₀.le hψ).2
    refine ⟨hHI,?_,?_⟩
    · change IntegrableOn (fun x => Real.exp (-θ*x)*(Z W q x-a*W x-k*deriv W x)) (Ioi 0)
      simp_rw [mul_sub,show ∀ x,Real.exp (-θ*x)*(a*W x)=a*(Real.exp (-θ*x)*W x) by intro; ring,
        show ∀ x,Real.exp (-θ*x)*(k*deriv W x)=k*(Real.exp (-θ*x)*deriv W x) by intro; ring]
      exact (hZI.sub (hL.const_mul a)).sub (hDI.const_mul k)
    · change tailLaplace H θ 0=tailLaplace G θ 0
      have hGL : tailLaplace G θ 0 = tailLaplace (Z W q) θ 0-a*tailLaplace W θ 0-k*tailLaplace (deriv W) θ 0 := by
        unfold tailLaplace
        dsimp only [G]
        simp_rw [mul_sub,show ∀ x,Real.exp (-θ*x)*(a*W x)=a*(Real.exp (-θ*x)*W x) by intro; ring,
          show ∀ x,Real.exp (-θ*x)*(k*deriv W x)=k*(Real.exp (-θ*x)*deriv W x) by intro; ring]
        have hI := integral_sub (hZI.sub (hL.const_mul a)) (hDI.const_mul k)
        simp only [Pi.sub_apply] at hI
        rw [hI,integral_sub hZI (hL.const_mul a),integral_const_mul,integral_const_mul]
      have hTe := (Bridges.negativeTailExponentDifference X r θ hr hθr.le).2
      rw [show tailLaplace H θ 0=_
          from hHL, hTe,hGL,hZL,hDL,hWH]
      simp only [mul_zero,Real.exp_zero,one_mul]
      have hk : k*W 0=0 := h0
      rw [show k*(θ*(X.ψ θ-q)⁻¹-W 0)=k*(θ*(X.ψ θ-q)⁻¹) by rw [mul_sub,hk,sub_zero]]
      dsimp only [a,k]
      have hN : X.ψ θ-q ≠ 0 := (sub_pos.mpr hψ).ne'
      field_simp
      ring
  exact Huniq
