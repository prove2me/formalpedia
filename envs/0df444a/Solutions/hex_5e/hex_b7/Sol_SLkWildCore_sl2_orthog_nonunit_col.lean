-- Prove2me | solution 1 for SLkWildCore.sl2_orthog_nonunit_col
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:20:13.334725+00:00
-- url     : https://prove2.me/submissions/c152e204-101c-4a3c-9a99-9da946727ba8

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution (p a b c d : Int) (hp : p ≥ 2)
    (ha : a % p = 0) (hc : c % p = 0) :
    det2 a b c d % p ≠ 1 % p := by
  unfold det2
  have h0 : (a * d - b * c) % p = 0 := by
    rw [Int.sub_emod, Int.mul_emod, ha, Int.mul_emod b c, hc]
    simp
  rw [h0]
  have h1 : 1 % p = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1]
  omega
