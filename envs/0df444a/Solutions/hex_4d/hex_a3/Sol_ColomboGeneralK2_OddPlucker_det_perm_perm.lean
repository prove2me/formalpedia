-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.det_perm_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:31.080381+00:00
-- url     : https://prove2.me/submissions/6e9e80d7-82aa-4a5f-93d8-818f108a90e6

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {m : Nat} (M : Matrix (Fin m) (Fin m) R)
    (r c : Equiv.Perm (Fin m)) :
    (M.submatrix r c).det = (r.sign : R) * (c.sign : R) * M.det := by
  calc
    (M.submatrix r c).det = ((M.submatrix r id).submatrix id c).det := by
      congr 1
    _ = (c.sign : R) * (M.submatrix r id).det := Matrix.det_permute' c _
    _ = (c.sign : R) * ((r.sign : R) * M.det) := by rw [Matrix.det_permute]
    _ = (r.sign : R) * (c.sign : R) * M.det := by ring
end ColomboGeneralK2.OddPlucker
