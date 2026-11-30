-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.qRow_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:35:21.363139+00:00
-- url     : https://prove2.me/submissions/bd4e4e5b-5bd4-4709-aee7-54a50ea1e673

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution (n : Nat) : qRow n 0 = 0 := by
  change (Fin.cycleIcc 1 (Fin.last (n + 1))).symm 0 = 0
  rw [Equiv.symm_apply_eq]
  exact (Fin.cycleIcc_of_lt (i := (1 : Fin (n + 2)))
    (j := Fin.last (n + 1)) (k := 0) (by simp)
    ).symm
end ColomboGeneralK2.OddPlucker
