-- Prove2me | solution 1 for SLkWildCore.sl2_orthog_nonunit_row
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:20:01.545536+00:00
-- url     : https://prove2.me/submissions/0e295b0c-da19-4169-85e5-119013733ca4

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution (p a b c d : Int) (hp : p ≥ 2)
    (ha : a % p = 0) (hb : b % p = 0) :
    det2 a b c d % p ≠ 1 % p := by
  unfold det2
  have h0 : (a * d - b * c) % p = 0 := by
    rw [Int.sub_emod, Int.mul_emod, ha, Int.mul_emod b c, hb]
    simp
  rw [h0]
  have h1 : 1 % p = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1]
  omega
