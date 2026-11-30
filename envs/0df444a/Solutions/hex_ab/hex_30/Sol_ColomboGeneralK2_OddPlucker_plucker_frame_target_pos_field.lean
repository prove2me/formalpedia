-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.plucker_frame_target_pos_field
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:46:58.496187+00:00
-- url     : https://prove2.me/submissions/dfe267bb-e423-4f4d-b4a2-92be08eb0455

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_63.hex_c1.Thm_ColomboGeneralK2_OddPlucker_plucker_frame_target_pos

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {n : Nat}
    (A : Matrix (Fin 2) (Fin 3) K)
    (B : Matrix (Fin 2) (Fin n) K)
    (C : Matrix (Fin n) (Fin 3) K)
    (D : Matrix (Fin n) (Fin n) K) (hD : D.det ≠ 0)
    (hden : 0 < (singletonFrame A B C D 1).det)
    (hsmall : 0 < (singletonFrame A B C D 0).det)
    (hbig : 0 < (pairFrame A B C D 1 2).det)
    (hcrossSmall : 0 ≤ (singletonFrame A B C D 2).det)
    (hcrossBig : 0 ≤ (pairFrame A B C D 0 1).det) :
    0 < (pairFrame A B C D 0 2).det := by
  letI : Invertible D.det := invertibleOfNonzero hD
  letI : Invertible D := Matrix.invertibleOfDetInvertible D
  exact plucker_frame_target_pos A B C D hden hsmall hbig hcrossSmall hcrossBig
end ColomboGeneralK2.OddPlucker
