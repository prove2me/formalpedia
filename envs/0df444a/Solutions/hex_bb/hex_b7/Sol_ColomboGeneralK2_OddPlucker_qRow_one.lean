-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.qRow_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:33:39.504505+00:00
-- url     : https://prove2.me/submissions/55129e4c-533a-4a5e-a497-79a8a969d52e

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution (n : Nat) : qRow n 1 = Fin.last (n + 1) := by
  change (Fin.cycleIcc 1 (Fin.last (n + 1))).symm 1 = Fin.last (n + 1)
  rw [Equiv.symm_apply_eq]
  exact (Fin.cycleIcc_of_last (i := (1 : Fin (n + 2)))
    (j := Fin.last (n + 1)) (Fin.le_last _)).symm
end ColomboGeneralK2.OddPlucker
