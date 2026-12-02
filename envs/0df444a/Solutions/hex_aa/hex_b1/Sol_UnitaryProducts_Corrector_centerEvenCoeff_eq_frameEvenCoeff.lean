-- Prove2me | solution 1 for UnitaryProducts.Corrector.centerEvenCoeff_eq_frameEvenCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:18:17.177294+00:00
-- url     : https://prove2.me/submissions/a25e7a64-15fb-47aa-bb58-59ab52aa38cd

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_74.hex_8a.Thm_UnitaryProducts_Corrector_summable_frameEvenCoeff
public import Theorems.hex_62.hex_97.Thm_UnitaryProducts_Corrector_centerEvenCoeff_eq_paired

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution (k : ℕ) :
    centerEvenCoeff k = (1 - (1 / 2 : ℝ) ^ (2 * k + 1)) * frameEvenCoeff k := by
  let a : ℕ → ℝ := fun m ↦ 2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2)
  have he : Summable (fun m ↦ a (2 * m)) := (summable_frameEvenCoeff k).comp_injective
    (fun _ _ h ↦ by omega)
  have ho : Summable (fun m ↦ a (2 * m + 1)) := (summable_frameEvenCoeff k).comp_injective
    (fun _ _ h ↦ by omega)
  have ht (m : ℕ) : a (2 * m + 1) = a m * (1 / 2 : ℝ) ^ (2 * k + 2) := by
    dsimp [a]
    push_cast
    rw [show 2 * π * (2 * (m : ℝ) + 1 + 1) = 2 * (2 * π * (m + 1)) by ring,
      mul_pow, one_div_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hodd : (∑' m, a (2 * m + 1)) = frameEvenCoeff k * (1 / 2 : ℝ) ^ (2 * k + 2) := by
    simp_rw [ht]
    exact tsum_mul_right
  have htotal : (∑' m, a (2 * m)) + (∑' m, a (2 * m + 1)) = frameEvenCoeff k :=
    tsum_even_add_odd (f := a) he ho
  have hcenter : centerEvenCoeff k = (∑' m, a (2 * m)) - ∑' m, a (2 * m + 1) := by
    rw [centerEvenCoeff_eq_paired, ← he.tsum_sub ho]
    apply tsum_congr
    intro m
    simp only [a, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    congr 2; ring
  rw [hcenter, hodd]
  rw [hodd] at htotal
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ] at htotal ⊢
  linarith
end UnitaryProducts.Corrector
