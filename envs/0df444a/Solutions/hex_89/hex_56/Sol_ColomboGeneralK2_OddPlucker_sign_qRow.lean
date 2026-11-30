-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.sign_qRow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:37:01.163288+00:00
-- url     : https://prove2.me/submissions/580984d2-6bde-4c9f-af4f-ce471b424611

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution (n : Nat) : (qRow n).sign = (-1 : ℤˣ) ^ n := by
  rw [qRow, Equiv.Perm.sign_inv,
    Fin.sign_cycleIcc_of_le (Fin.le_last (1 : Fin (n + 2)))]
  congr 1
end ColomboGeneralK2.OddPlucker
