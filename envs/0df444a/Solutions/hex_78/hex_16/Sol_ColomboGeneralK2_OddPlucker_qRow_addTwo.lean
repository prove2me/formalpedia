-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.qRow_addTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:35:49.315481+00:00
-- url     : https://prove2.me/submissions/3acd58c7-ae85-4911-bc06-98066247be9d

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution (n : Nat) (x : Fin n) :
    qRow n ⟨(x : Nat) + 2, by omega⟩ = ⟨(x : Nat) + 1, by omega⟩ := by
  change (Fin.cycleIcc 1 (Fin.last (n + 1))).symm ⟨(x : Nat) + 2, by omega⟩ = _
  rw [Equiv.symm_apply_eq]
  rw [Fin.cycleIcc_of_ge_of_lt (i := (1 : Fin (n + 2)))
    (j := Fin.last (n + 1)) (k := ⟨(x : Nat) + 1, by omega⟩)
    (by change 1 ≤ (x : Nat) + 1; omega)
    (by change (x : Nat) + 1 < n + 1; omega)]
  apply Fin.ext
  change (x : Nat) + 2 = ((x : Nat) + 1 + 1) % (n + 2)
  rw [Nat.mod_eq_of_lt (by omega)]
end ColomboGeneralK2.OddPlucker
