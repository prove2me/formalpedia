-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.sign_qBigPJLast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:27:23.604219+00:00
-- url     : https://prove2.me/submissions/3ea29a93-d1d4-4146-a31b-afcf4fccf4ca

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_89.hex_56.Thm_ColomboGeneralK2_OddPlucker_sign_qRow
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {n : Nat} (p : Fin (n + 3)) (hp0 : 0 < p) :
    (qBigPJLast p hp0).sign =
      (-1 : ℤˣ) ^ ((p : Nat) - 1) * (-1 : ℤˣ) ^ n := by
  simp [qBigPJLast, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
    Fin.sign_cycleRange, afterFirstPos, sign_qRow]
end ColomboGeneralK2.OddPlucker
