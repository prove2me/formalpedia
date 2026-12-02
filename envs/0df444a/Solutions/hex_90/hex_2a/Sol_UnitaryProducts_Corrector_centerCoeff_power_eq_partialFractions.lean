-- Prove2me | solution 1 for UnitaryProducts.Corrector.centerCoeff_power_eq_partialFractions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:24:25.328161+00:00
-- url     : https://prove2.me/submissions/c5e72752-ecdc-4e61-8778-21028b311fa9

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_12.hex_83.Thm_UnitaryProducts_Corrector_hasSum_partialFraction_geometric
public import Theorems.hex_4c.hex_10.Thm_UnitaryProducts_Corrector_summable_partialFraction_power
public import Theorems.hex_66.hex_0d.Thm_UnitaryProducts_Corrector_centerCoeff_even
public import Theorems.hex_3e.hex_2e.Thm_UnitaryProducts_Corrector_centerCoeff_odd
public import Theorems.hex_6d.hex_5a.Thm_UnitaryProducts_Corrector_summable_centerCoeff_power

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    (∑' n : ℕ, centerCoeff n * x ^ n) =
      ∑' m : ℕ, (-1 : ℝ) ^ m * (2 / ((2 * π * (m + 1 : ℝ)) ^ 2 - x ^ 2)) := by
  let f : ℕ → ℕ → ℝ := fun k m ↦
    (-1 : ℝ) ^ m * (2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2) * x ^ (2 * k))
  have hprod : Summable (Function.uncurry f) := by
    apply (summable_partialFraction_power hx).of_norm_bounded
    intro p
    change ‖(-1 : ℝ) ^ p.2 *
      (2 / (2 * π * (p.2 + 1 : ℝ)) ^ (2 * p.1 + 2) * x ^ (2 * p.1))‖ ≤ _
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (show 0 ≤ 2 / (2 * π * (p.2 + 1 : ℝ)) ^ (2 * p.1 + 2) from by positivity),
      (even_two_mul p.1).pow_abs, le_refl]
  have he : Summable (fun k : ℕ ↦ centerCoeff (2 * k) * x ^ (2 * k)) :=
    (summable_centerCoeff_power hx).comp_injective
      (fun _ _ h ↦ by omega)
  have ho : Summable (fun k : ℕ ↦ centerCoeff (2 * k + 1) * x ^ (2 * k + 1)) := by
    simp only [centerCoeff_odd, zero_mul, summable_zero]
  have hsplit := tsum_even_add_odd (f := fun n : ℕ ↦ centerCoeff n * x ^ n) he ho
  simp only [centerCoeff_even, centerCoeff_odd, zero_mul, tsum_zero, add_zero] at hsplit
  calc
    _ = ∑' k, centerEvenCoeff k * x ^ (2 * k) := hsplit.symm
    _ = ∑' k, ∑' m, f k m := by
      apply tsum_congr
      intro k
      rw [centerEvenCoeff, ← tsum_mul_right]
      apply tsum_congr
      intro m
      dsimp [f]
      ring
    _ = ∑' m, ∑' k, f k m := hprod.tsum_comm.symm
    _ = _ := by
      apply tsum_congr
      intro m
      rw [show (∑' k, f k m) = (-1 : ℝ) ^ m *
        (∑' k : ℕ, 2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2) * x ^ (2 * k)) from tsum_mul_left]
      rw [(hasSum_partialFraction_geometric (by positivity)
        (hx.trans_le (by calc
          2 * π = 2 * π * 1 := by ring
          _ ≤ 2 * π * (m + 1 : ℝ) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) m]))).tsum_eq]
end UnitaryProducts.Corrector
