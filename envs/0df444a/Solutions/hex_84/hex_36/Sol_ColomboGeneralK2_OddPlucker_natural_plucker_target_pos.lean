-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.natural_plucker_target_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:29:53.80288+00:00
-- url     : https://prove2.me/submissions/ed820f74-5eb3-46a0-915e-159a3af1d7f0

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_3e.hex_0a.Thm_ColomboGeneralK2_OddPlucker_natural_plucker_frame

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {n : Nat} {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K]
    (X : Matrix (Fin (n + 2)) (Fin (n + 3)) K)
    (p : Fin (n + 3)) (hp0 : 0 < p) (hpLast : p < Fin.last (n + 2))
    (hD : (X.submatrix (middleEmb n) (commonColEmb p)).det ≠ 0)
    (hden : 0 < denMinor X)
    (hsmall : 0 < smallJOneMinor X p hpLast)
    (hbig : 0 < bigPJLastMinor X)
    (hcrossSmall : 0 ≤ smallJLastMinor X p)
    (hcrossBig : 0 ≤ bigJOnePMinor X) :
    0 < targetMinor X p := by
  have hprod : 0 < denMinor X * targetMinor X p := by
    rw [natural_plucker_frame X p hp0 hpLast hD]
    exact add_pos_of_pos_of_nonneg (mul_pos hsmall hbig)
      (mul_nonneg hcrossSmall hcrossBig)
  exact pos_of_mul_pos_right hprod hden.le
end ColomboGeneralK2.OddPlucker
