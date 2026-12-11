-- Prove2me | solution 2 for HeisenbergDavenport.hmul_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:04:41.325877+00:00
-- url     : https://prove2.me/submissions/845e3b74-28c7-41f5-89b2-d1179c9e7938

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (k : Nat) (u v w : HElem) :
    hmul k (hmul k u v) w = hmul k u (hmul k v w) := by
  unfold hmul det2
  simp only [HElem.mk.injEq, Int.add_mul, Int.mul_add, Int.mul_sub]
  refine ⟨by omega, by omega, by omega⟩
