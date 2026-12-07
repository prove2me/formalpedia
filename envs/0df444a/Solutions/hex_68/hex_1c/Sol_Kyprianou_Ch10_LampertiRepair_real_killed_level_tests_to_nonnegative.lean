-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.real_killed_level_tests_to_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:58:54.193408+00:00
-- url     : https://prove2.me/submissions/a46f606d-853c-4d9a-b4c1-2a4ad9439c76

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S R A : Set Ω)
    (X Y : Ω → ℝ) (q C : ℝ)
    (hX : Integrable (S.indicator (fun w => Real.exp (-q * X w))) (P.restrict A))
    (hY : Integrable (R.indicator (fun w => Real.exp (-q * Y w))) (P.restrict A))
    (hTest :
      (∫ w in A, R.indicator (fun w => Real.exp (-q * Y w)) w ∂P) =
        Real.exp C * ∫ w in A, S.indicator (fun w => Real.exp (-q * X w)) w ∂P) :
    (∫⁻ w in A, R.indicator (fun w => ENNReal.ofReal (Real.exp (-q * Y w))) w ∂P) =
      ∫⁻ w in A, S.indicator (fun w => ENNReal.ofReal (Real.exp (C - q * X w))) w ∂P := by
  let U := S.indicator (fun w => Real.exp (-q * X w))
  let V := R.indicator (fun w => Real.exp (-q * Y w))
  have hU (w : Ω) : 0 ≤ U w := by by_cases h : w ∈ S <;> simp [U,h,Real.exp_nonneg]
  have hV (w : Ω) : 0 ≤ V w := by by_cases h : w ∈ R <;> simp [V,h,Real.exp_nonneg]
  have hVeq (w : Ω) :
      R.indicator (fun w => ENNReal.ofReal (Real.exp (-q * Y w))) w =
        ENNReal.ofReal (V w) := by
    by_cases h : w ∈ R <;> simp [V,h]
  have hUeq (w : Ω) :
      S.indicator (fun w => ENNReal.ofReal (Real.exp (C - q * X w))) w =
        ENNReal.ofReal (Real.exp C * U w) := by
    by_cases h : w ∈ S <;> simp [U,h,sub_eq_add_neg,Real.exp_add]
  simp_rw [hVeq,hUeq]
  rw [← ofReal_integral_eq_lintegral_ofReal hY (Filter.Eventually.of_forall hV),
    ← ofReal_integral_eq_lintegral_ofReal (hX.const_mul _) (Filter.Eventually.of_forall
      fun w => mul_nonneg (Real.exp_nonneg _) (hU w)),
    integral_const_mul]
  exact congrArg ENNReal.ofReal hTest
