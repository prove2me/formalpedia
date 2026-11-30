-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.frontPerm_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:33:35.267321+00:00
-- url     : https://prove2.me/submissions/94ffc03d-1b74-41f0-a276-f7d14533bc37

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {m : Nat} (p : Fin (m + 1)) : frontPerm p 0 = p := by
  change (Fin.cycleRange p).symm 0 = p
  rw [Equiv.symm_apply_eq]
  exact (Fin.cycleRange_self p).symm
end ColomboGeneralK2.OddPlucker
