-- Prove2me | solution 1 for UnitaryProducts.Corrector.centerEvenCoeff_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:18:15.206764+00:00
-- url     : https://prove2.me/submissions/befd554a-3426-4565-b9a8-2f57fa869b7c

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Theorems.hex_74.hex_8a.Thm_UnitaryProducts_Corrector_summable_frameEvenCoeff
public import Theorems.hex_ac.hex_69.Thm_UnitaryProducts_Corrector_centerEvenCoeff_pair_pos
public import Theorems.hex_62.hex_97.Thm_UnitaryProducts_Corrector_centerEvenCoeff_eq_paired

set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution (k : ℕ) : 0 < centerEvenCoeff k := by
  rw [centerEvenCoeff_eq_paired]
  have hs := ((summable_frameEvenCoeff k).comp_injective
    (show Function.Injective (fun m : ℕ ↦ 2 * m) from fun _ _ h ↦ by simp only at h; omega)).sub
      ((summable_frameEvenCoeff k).comp_injective
        (show Function.Injective (fun m : ℕ ↦ 2 * m + 1) from fun _ _ h ↦ by simp only at h; omega))
  have hs' : Summable (fun m : ℕ ↦
      2 / (2 * π * (2 * m + 1 : ℝ)) ^ (2 * k + 2) -
        2 / (2 * π * (2 * m + 2 : ℝ)) ^ (2 * k + 2)) :=
    hs.congr fun m ↦ by
      simp only [Pi.sub_apply, Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      congr 2; ring
  exact (centerEvenCoeff_pair_pos k 0).trans_le
    (hs'.le_tsum 0 (fun m _ ↦ (centerEvenCoeff_pair_pos k m).le))
end UnitaryProducts.Corrector
