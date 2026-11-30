-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.plucker_frame
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:36:55.223032+00:00
-- url     : https://prove2.me/submissions/b8499d79-b3eb-4a4c-b1a3-fb90037a9446

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {n : Nat}
    (A : Matrix (Fin 2) (Fin 3) R)
    (B : Matrix (Fin 2) (Fin n) R)
    (C : Matrix (Fin n) (Fin 3) R)
    (D : Matrix (Fin n) (Fin n) R) [Invertible D] :
    (singletonFrame A B C D 1).det * (pairFrame A B C D 0 2).det =
      (singletonFrame A B C D 0).det * (pairFrame A B C D 1 2).det +
        (singletonFrame A B C D 2).det * (pairFrame A B C D 0 1).det := by
  let S : Matrix (Fin 2) (Fin 3) R := A - B * ⅟D * C
  have hsingle (x : Fin 3) :
      (singletonFrame A B C D x).det = D.det * S 0 x := by
    rw [singletonFrame, Matrix.det_fromBlocks₂₂ (fun _ _ : Fin 1 => A 0 x) (fun (_ : Fin 1) j => B 0 j) (fun i (_ : Fin 1) => C i x) D]
    apply congrArg (fun z ↦ D.det * z)
    rw [Matrix.det_unique]
    simp only [S, Matrix.sub_apply, Matrix.mul_apply]
    rfl
  have hpair (x y : Fin 3) :
      (pairFrame A B C D x y).det =
        D.det * (S 0 x * S 1 y - S 0 y * S 1 x) := by
    rw [pairFrame, Matrix.det_fromBlocks₂₂, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.submatrix_apply, id_eq,
      pairSelection, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [S, Matrix.sub_apply, Matrix.mul_apply]
  rw [hsingle, hsingle, hsingle, hpair, hpair, hpair]
  ring
end ColomboGeneralK2.OddPlucker
