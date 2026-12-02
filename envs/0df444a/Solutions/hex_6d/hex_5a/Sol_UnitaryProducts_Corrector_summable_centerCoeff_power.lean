-- Prove2me | solution 1 for UnitaryProducts.Corrector.summable_centerCoeff_power
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:21:00.903658+00:00
-- url     : https://prove2.me/submissions/12d8daf6-715d-4df8-a7b3-f3d29a67af1b

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_b4.hex_5d.Thm_UnitaryProducts_Corrector_frameCoeff_odd
public import Theorems.hex_f5.hex_b3.Thm_UnitaryProducts_Corrector_summable_frameCoeff_power
public import Theorems.hex_3e.hex_2e.Thm_UnitaryProducts_Corrector_centerCoeff_odd
public import Theorems.hex_33.hex_aa.Thm_UnitaryProducts_Corrector_centerCoeff_nonneg
public import Theorems.hex_f7.hex_33.Thm_UnitaryProducts_Corrector_centerCoeff_le_frameCoeff

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    Summable (fun n : ℕ ↦ centerCoeff n * x ^ n) := by
  apply (summable_frameCoeff_power hx).of_norm_bounded
  intro n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (centerCoeff_nonneg _),
      abs_pow, (even_two_mul k).pow_abs]
    exact mul_le_mul_of_nonneg_right (centerCoeff_le_frameCoeff _) ((even_two_mul k).pow_nonneg x)
  · simp only [centerCoeff_odd, frameCoeff_odd, zero_mul, norm_zero, le_refl]
end UnitaryProducts.Corrector
