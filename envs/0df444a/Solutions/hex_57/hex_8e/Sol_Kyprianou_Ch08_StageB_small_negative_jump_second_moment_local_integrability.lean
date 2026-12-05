-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.small_negative_jump_second_moment_local_integrability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:40:22.118229+00:00
-- url     : https://prove2.me/submissions/2e805b99-4a2d-4c8e-9a37-69145c58e0aa

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter Function
set_option autoImplicit false

theorem solution (J : Measure ℝ) [SigmaFinite J]
    (hSupp : ∀ᵐ b ∂J, 0 ≤ b) (hSq : Integrable (fun b : ℝ => b^2) J) :
    ∀ u : ℝ, 0 < u →
      IntervalIntegrable (fun v : ℝ => ∫ b, (Real.exp (-b*v)-1+b*v)/v ∂J) volume 0 u := by
  intro u hu
  let μ := volume.restrict (Ioc (0 : ℝ) u)
  let K (b v : ℝ) := (Real.exp (-b*v)-1+b*v)/v
  let C := ∫ v : ℝ, v ∂μ
  have hm : Measurable (uncurry K) := by dsimp [K,uncurry]; fun_prop
  have hμp : ∀ᵐ v ∂μ, 0 < v :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun _ h => h.1)
  have hI : Integrable (fun v : ℝ => v) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mp
      (continuous_id.intervalIntegrable 0 u)
  have hBound (b v : ℝ) (hb : 0 ≤ b) (hv : 0 < v) :
      0 ≤ K b v ∧ K b v ≤ b^2*v := by
    let t := b*v
    have ht : 0 ≤ t := mul_nonneg hb hv.le
    have hn : 0 ≤ Real.exp (-t) - 1 + t := by linarith [Real.add_one_le_exp (-t)]
    have hsq : Real.exp (-t) - 1 + t ≤ t^2 := by
      by_cases hh : t ≤ 1
      · have hx : |(-t)| ≤ 1 := by simpa only [abs_neg, abs_of_nonneg ht] using hh
        have hb := Real.abs_exp_sub_one_sub_id_le hx
        have hnn : 0 ≤ Real.exp (-t) - 1 - (-t) := by linarith
        rw [abs_of_nonneg hnn, neg_sq] at hb
        linarith
      · have hE := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
        have ht' : 1 ≤ t := le_of_lt (lt_of_not_ge hh)
        have hs : t ≤ t^2 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
        linarith
    refine ⟨?_,?_⟩
    · apply div_nonneg _ hv.le
      simpa only [t, neg_mul] using hn
    · apply (div_le_iff₀ hv).mpr
      change Real.exp (-b*v) - 1 + b*v ≤ (b^2*v)*v
      have hEq : t^2 = (b^2*v)*v := by dsimp [t]; ring
      rw [← hEq]
      simpa only [t, neg_mul] using hsq
  have hKm (b : ℝ) : AEStronglyMeasurable (K b) μ := by
    have hh : Measurable (K b) := by dsimp [K]; fun_prop
    exact hh.aestronglyMeasurable
  have hKi (b : ℝ) (hb : 0 ≤ b) : Integrable (K b) μ :=
    (hI.const_mul (b^2)).mono_nonneg (hKm b) (hμp.mono fun v hv => (hBound b v hb hv).1)
      (hμp.mono fun v hv => (hBound b v hb hv).2)
  have hD : Integrable (fun b => b^2*C) J := hSq.mul_const C
  have hProd : Integrable (uncurry K) (J.prod μ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨hSupp.mono hKi,?_⟩
    apply hD.mono_nonneg hm.aestronglyMeasurable.norm.integral_prod_right'
    · exact ae_of_all _ fun b => integral_nonneg fun v => norm_nonneg _
    · apply hSupp.mono
      intro b hb
      calc
        (∫ v, ‖uncurry K (b,v)‖ ∂μ) = ∫ v, K b v ∂μ := by
          apply integral_congr_ae
          exact hμp.mono fun v hv => by
            simp only [uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (hBound b v hb hv).1]
        _ ≤ ∫ v, b^2*v ∂μ := integral_mono_ae (hKi b hb) (hI.const_mul (b^2))
          (hμp.mono fun v hv => (hBound b v hb hv).2)
        _ = b^2*C := integral_const_mul _ _
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mpr hProd.integral_prod_right
