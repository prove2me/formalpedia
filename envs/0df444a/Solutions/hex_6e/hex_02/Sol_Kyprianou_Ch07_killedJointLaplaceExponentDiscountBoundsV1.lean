-- Prove2me | solution 1 for Kyprianou.Ch07.killedJointLaplaceExponentDiscountBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T12:46:46.668265+00:00
-- url     : https://prove2.me/submissions/6bbdbc76-1bd7-4b3c-ac0a-ecd17a29bc58

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped Topology Classical
set_option autoImplicit false

/-- For nonnegative time and height tests of a possibly killed process,
the difference of the joint and height-only Laplace exponents is bounded
by the time-only exponent. No independence between the two coordinates
is required. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S H : ℝ → Ω → ℝ) (alive : ℝ → Set Ω)
    (a b c : ℝ)
    (hNonneg : ∀ r : ℝ, 0 < r → ∀ᵐ w ∂P, 0 ≤ S r w ∧ 0 ≤ H r w)
    (hMeas : ∀ r : ℝ, 0 < r → MeasurableSet (alive r) ∧
      AEMeasurable (S r) P ∧ AEMeasurable (H r) P)
    (hA : ∀ r : ℝ, 0 < r →
      (∫ w, if w ∈ alive r then Real.exp (-H r w) else 0 ∂P) = Real.exp (-r*a))
    (hB : ∀ r : ℝ, 0 < r →
      (∫ w, if w ∈ alive r then Real.exp (-S r w-H r w) else 0 ∂P) = Real.exp (-r*b))
    (hC : ∀ r : ℝ, 0 < r →
      (∫ w, if w ∈ alive r then Real.exp (-S r w) else 0 ∂P) = Real.exp (-r*c)) :
    a ≤ b ∧ b ≤ a+c := by
  classical
  let U (r : ℝ) (w : Ω) := if w ∈ alive r then Real.exp (-H r w) else 0
  let V (r : ℝ) (w : Ω) := if w ∈ alive r then Real.exp (-S r w-H r w) else 0
  let W (r : ℝ) (w : Ω) := if w ∈ alive r then Real.exp (-S r w) else 0
  have hBounds (r : ℝ) (hr : 0 < r) :
      ∀ᵐ w ∂P, (0 ≤ U r w ∧ U r w ≤ 1) ∧
        (0 ≤ W r w ∧ W r w ≤ 1) ∧ V r w = U r w * W r w := by
    filter_upwards [hNonneg r hr] with w hw
    by_cases h : w ∈ alive r
    · simp only [U,V,W,h,if_true]
      refine ⟨⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith [hw.2])⟩,
        ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith [hw.1])⟩,?_⟩
      rw [show -S r w-H r w = -H r w + -S r w by ring, Real.exp_add]
    · simp [U,V,W,h]
  have hInt (r : ℝ) (hr : 0 < r) : Integrable (U r) P ∧ Integrable (V r) P ∧ Integrable (W r) P := by
    obtain ⟨hE,hS,hH⟩ := hMeas r hr
    have hUm : AEMeasurable (U r) P := by
      change AEMeasurable ((alive r).indicator (fun w => Real.exp (-H r w))) P
      exact (Real.continuous_exp.measurable.comp_aemeasurable hH.neg).indicator hE
    have hWm : AEMeasurable (W r) P := by
      change AEMeasurable ((alive r).indicator (fun w => Real.exp (-S r w))) P
      exact (Real.continuous_exp.measurable.comp_aemeasurable hS.neg).indicator hE
    have hVm : AEMeasurable (V r) P := by
      change AEMeasurable ((alive r).indicator (fun w => Real.exp (-S r w-H r w))) P
      exact (Real.continuous_exp.measurable.comp_aemeasurable (hS.neg.sub hH)).indicator hE
    refine ⟨(integrable_const (1:ℝ)).mono' hUm.aestronglyMeasurable ?_,
      (integrable_const (1:ℝ)).mono' hVm.aestronglyMeasurable ?_,
      (integrable_const (1:ℝ)).mono' hWm.aestronglyMeasurable ?_⟩
    · filter_upwards [hBounds r hr] with w hw
      simpa [Real.norm_eq_abs,abs_of_nonneg hw.1.1] using hw.1.2
    · filter_upwards [hBounds r hr] with w hw
      rw [hw.2.2,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw.1.1 hw.2.1.1)]
      exact mul_le_one₀ hw.1.2 hw.2.1.1 hw.2.1.2
    · filter_upwards [hBounds r hr] with w hw
      simpa [Real.norm_eq_abs,abs_of_nonneg hw.2.1.1] using hw.2.1.2
  have hIneq (r : ℝ) (hr : 0 < r) :
      Real.exp (-r*b) ≤ Real.exp (-r*a) ∧
      Real.exp (-r*a)-Real.exp (-r*b) ≤ 1-Real.exp (-r*c) := by
    obtain ⟨hiU,hiV,hiW⟩ := hInt r hr
    have hVU : V r ≤ᵐ[P] U r := by
      filter_upwards [hBounds r hr] with w hw
      change V r w ≤ U r w
      rw [hw.2.2]
      exact mul_le_of_le_one_right hw.1.1 hw.2.1.2
    have hDiff : (fun w => U r w - V r w) ≤ᵐ[P] (fun w => 1 - W r w) := by
      filter_upwards [hBounds r hr] with w hw
      change U r w-V r w ≤ 1-W r w
      rw [hw.2.2,← mul_one_sub]
      exact mul_le_of_le_one_left (sub_nonneg.mpr hw.2.1.2) hw.1.2
    have hi := integral_mono_ae hiV hiU hVU
    change (∫ w,V r w ∂P) ≤ ∫ w,U r w ∂P at hi
    have hd := integral_mono_ae (hiU.sub hiV) ((integrable_const (1:ℝ)).sub hiW) hDiff
    change (∫ w,U r w - V r w ∂P) ≤ ∫ w,1-W r w ∂P at hd
    rw [integral_sub hiU hiV,integral_sub (integrable_const (1:ℝ)) hiW,
      integral_const] at hd
    have hP : P.real univ = 1 := by simp
    rw [hP, one_smul] at hd
    exact ⟨by simpa only [U,V,hA r hr,hB r hr] using hi,
      by simpa only [U,V,W,hA r hr,hB r hr,hC r hr] using hd⟩
  constructor
  · have h := Real.exp_le_exp.mp (hIneq 1 (by norm_num)).1
    linarith
  · have hLim (k : ℝ) : Tendsto (fun r : ℝ => (1-Real.exp (-r*k))/r)
        (𝓝[Ioi 0] (0:ℝ)) (𝓝 k) := by
      have hD : HasDerivAt (fun r : ℝ => 1-Real.exp (-r*k)) k 0 := by
        have hLin : HasDerivAt (fun r : ℝ => -r*k) (-k) 0 := by
          simpa using ((hasDerivAt_id (0:ℝ)).neg.mul_const k)
        have hExp : HasDerivAt (fun r : ℝ => Real.exp (-r*k)) (-k) 0 := by
          simpa using hLin.exp
        simpa only [Pi.sub_def, zero_sub, neg_neg] using (hasDerivAt_const (0:ℝ) (1:ℝ)).sub hExp
      have hh := hD.tendsto_slope_zero
      have hne : 𝓝[Ioi (0:ℝ)] 0 ≤ 𝓝[≠] (0:ℝ) :=
        nhdsWithin_mono _ (fun x hx => ne_of_gt hx)
      have h := hh.mono_left hne
      simpa [div_eq_mul_inv,smul_eq_mul,mul_comm] using h
    have hEventually : ∀ᶠ r : ℝ in 𝓝[Ioi 0] (0:ℝ),
        (1-Real.exp (-r*b))/r ≤ (1-Real.exp (-r*a))/r + (1-Real.exp (-r*c))/r := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have h := (hIneq r hr).2
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hr.le
    exact le_of_tendsto_of_tendsto (hLim b) ((hLim a).add (hLim c)) hEventually
