-- Prove2me | solution 1 for UnitaryProducts.Corrector.summable_norm_positiveFrameSeries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:07:53.534151+00:00
-- url     : https://prove2.me/submissions/f0033f59-4688-48f3-b7ee-b987d6dc0562

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Theorems.hex_82.hex_cf.Thm_UnitaryProducts_Corrector_summable_frameBound_majorant
public import Theorems.hex_93.hex_fa.Thm_UnitaryProducts_Corrector_frameCoeff_nonneg


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
omit [CompleteSpace A]
namespace UnitaryProducts.Corrector
theorem _root_.solution (a : A) (ha : ‖a‖ < 2 * π) :
    Summable (fun n : ℕ ↦ ‖(frameCoeff n : ℂ) • a ^ n‖) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ ?_) (summable_frameBound_majorant (norm_nonneg a) ha)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (frameCoeff_nonneg n)]
  exact mul_le_mul_of_nonneg_left (norm_pow_le a n) (frameCoeff_nonneg n)
end UnitaryProducts.Corrector
