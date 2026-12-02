-- Prove2me | solution 1 for UnitaryProducts.Corrector.norm_cubicPowDerivative_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:25:26.385941+00:00
-- url     : https://prove2.me/submissions/15432aa4-47e5-4250-b197-bd5edda1d62a

module
public import Mathlib
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
omit [NormedAlgebra ℂ A] [CompleteSpace A]
namespace UnitaryProducts.Corrector
theorem _root_.solution {a b : A} {r : ℝ} (ha : ‖a‖ ≤ r) (n : ℕ) :
    ‖cubicPowDerivative a b n‖ ≤ n * r ^ (n - 1) * ‖b‖ := by
  have hr : 0 ≤ r := (norm_nonneg (a)).trans ha
  unfold cubicPowDerivative
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
      ‖a ^ (n - 1 - j) * b * a ^ j‖ ≤ r ^ (n - 1) * ‖b‖ := by
    have hjn := Finset.mem_range.mp hj
    have hp : (n - 1 - j) + j = n - 1 := by omega
    calc
      ‖a ^ (n - 1 - j) * b * a ^ j‖ ≤
          ‖a ^ (n - 1 - j)‖ * ‖b‖ * ‖a ^ j‖ := norm_mul₃_le
      _ ≤ r ^ (n - 1 - j) * ‖b‖ * r ^ j := by
        gcongr <;> exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ha _)
      _ = r ^ (n - 1) * ‖b‖ := by
        rw [mul_right_comm, ← pow_add, hp]
  refine (norm_sum_le_of_le _ hterm).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring
end UnitaryProducts.Corrector
