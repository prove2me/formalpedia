-- Prove2me | solution 1 for UnitaryProducts.Corrector.centerEvenCoeff_eq_paired
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:08:31.756555+00:00
-- url     : https://prove2.me/submissions/75dc98c5-d074-41c5-a10b-21803e896b9b

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_f6.hex_9e.Thm_UnitaryProducts_Corrector_summable_centerEvenCoeff

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
set_option maxHeartbeats 800000
namespace UnitaryProducts.Corrector
theorem _root_.solution (k : ℕ) :
    centerEvenCoeff k = ∑' m : ℕ,
      (2 / (2 * π * (2 * m + 1 : ℝ)) ^ (2 * k + 2) -
        2 / (2 * π * (2 * m + 2 : ℝ)) ^ (2 * k + 2)) := by
  let f : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m *
    (2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2))
  have he := (summable_centerEvenCoeff k).comp_injective
    (show Function.Injective (fun m : ℕ ↦ 2 * m) from fun _ _ h ↦ by simp only at h; omega)
  have ho := (summable_centerEvenCoeff k).comp_injective
    (show Function.Injective (fun m : ℕ ↦ 2 * m + 1) from fun _ _ h ↦ by simp only at h; omega)
  calc
    centerEvenCoeff k = (∑' m, f (2 * m)) + ∑' m, f (2 * m + 1) :=
      (tsum_even_add_odd he ho).symm
    _ = ∑' m, (f (2 * m) + f (2 * m + 1)) := (he.tsum_add ho).symm
    _ = _ := by
      apply tsum_congr
      intro m
      simp only [f, even_two_mul, Even.neg_one_pow, pow_add, pow_one, one_mul,
        neg_one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      congr 2; ring
end UnitaryProducts.Corrector
