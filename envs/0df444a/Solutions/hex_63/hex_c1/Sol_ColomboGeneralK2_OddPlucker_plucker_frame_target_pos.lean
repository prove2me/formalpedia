-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.plucker_frame_target_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:39.834431+00:00
-- url     : https://prove2.me/submissions/eda87546-adbd-4382-bc48-f54a90e3214b

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_74.hex_d4.Thm_ColomboGeneralK2_OddPlucker_plucker_frame

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
variable [LinearOrder R] [IsStrictOrderedRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {n : Nat}
    (A : Matrix (Fin 2) (Fin 3) R)
    (B : Matrix (Fin 2) (Fin n) R)
    (C : Matrix (Fin n) (Fin 3) R)
    (D : Matrix (Fin n) (Fin n) R) [Invertible D]
    (hden : 0 < (singletonFrame A B C D 1).det)
    (hsmall : 0 < (singletonFrame A B C D 0).det)
    (hbig : 0 < (pairFrame A B C D 1 2).det)
    (hcrossSmall : 0 ≤ (singletonFrame A B C D 2).det)
    (hcrossBig : 0 ≤ (pairFrame A B C D 0 1).det) :
    0 < (pairFrame A B C D 0 2).det := by
  have hprod : 0 < (singletonFrame A B C D 1).det *
      (pairFrame A B C D 0 2).det := by
    rw [plucker_frame]
    exact add_pos_of_pos_of_nonneg (mul_pos hsmall hbig)
      (mul_nonneg hcrossSmall hcrossBig)
  exact pos_of_mul_pos_right hprod hden.le
end ColomboGeneralK2.OddPlucker
