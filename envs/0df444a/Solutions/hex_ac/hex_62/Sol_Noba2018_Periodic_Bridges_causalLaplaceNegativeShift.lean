-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.causalLaplaceNegativeShift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:40:11.843214+00:00
-- url     : https://prove2.me/submissions/f7a30a9e-b68f-4982-ad28-2d4006f81e29

import Theorems.hex_2f.hex_69.Thm_AvramDividend_Classical_weightedLaplace_integral_shift_real
import Theorems.hex_c1.hex_40.Thm_AvramDividend_Classical_weightedLaplace_integral_Ioi_of_zero_negative
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
open MeasureTheory Set Filter AvramDividend.Classical
noncomputable section
set_option autoImplicit false

theorem solution (U : ℝ → ℝ) (hU0 : ∀ x < 0, U x = 0)
    (hUnn : ∀ x, 0 ≤ U x) (hUm : Monotone U)
    (θ : ℝ) (hInt : IntegrableOn (fun x => Real.exp (-(θ*x))*U x) (Ioi 0))
    (y : ℝ) (hy : y ≤ 0) :
    IntegrableOn (fun x => Real.exp (-(θ*x))*U (x+y)) (Ioi 0) ∧
    (∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*U (x+y)) =
      Real.exp (θ*y)*(∫ x in Ioi (0 : ℝ), Real.exp (-(θ*x))*U x) := by
  refine ⟨?_,?_⟩
  · have hmU := hUm.measurable.comp (measurable_id.add (measurable_const : Measurable (fun _ : ℝ => y)))
    have hmE : Measurable (fun x : ℝ => Real.exp (-(θ*x))) := by fun_prop
    apply hInt.mono' (hmE.mul hmU).aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      change ‖Real.exp (-(θ*x))*U (x+y)‖ ≤ Real.exp (-(θ*x))*U x
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hUnn _))]
      exact mul_le_mul_of_nonneg_left (hUm (by linarith)) (Real.exp_nonneg _)
  · have hOt (z : ℝ) (hz : z < 0) : U (z+y) = 0 := hU0 _ (by linarith)
    rw [← weightedLaplace_integral_Ioi_of_zero_negative (fun z => U (z+y)) θ hOt,
      weightedLaplace_integral_shift_real U θ y,
      weightedLaplace_integral_Ioi_of_zero_negative U θ hU0]
