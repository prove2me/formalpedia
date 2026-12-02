-- Prove2me | solution 1 for UnitaryProducts.PaperProof.NonnegativeSeries.summable_norm_derivative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:29:12.374639+00:00
-- url     : https://prove2.me/submissions/5b717c96-98cb-48de-acfb-b432c7c3f8b1

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_6e.hex_b6.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_summable_derivative
public import Theorems.hex_45.hex_9e.Thm_UnitaryProducts_Corrector_norm_cubicPowDerivative_le


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
omit [CompleteSpace A]
namespace UnitaryProducts.PaperProof
namespace NonnegativeSeries
theorem _root_.solution {c : ℕ → ℝ}
    (hc : NonnegativeSeries c) {a b : A} {r : ℝ}
    (ha : ‖a‖ ≤ r) (hr : r < 2 * π) :
    Summable (fun n ↦ ‖(c n : ℂ) • cubicPowDerivative a b n‖) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((hc.summable_derivative ((norm_nonneg a).trans ha) hr).mul_right ‖b‖)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.nonneg n)]
  exact (mul_le_mul_of_nonneg_left (norm_cubicPowDerivative_le ha n)
    (hc.nonneg n)).trans_eq (by ring)
end NonnegativeSeries
end UnitaryProducts.PaperProof
