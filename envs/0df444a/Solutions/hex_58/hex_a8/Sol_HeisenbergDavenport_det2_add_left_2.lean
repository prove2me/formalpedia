-- Prove2me | solution 2 for HeisenbergDavenport.det2_add_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:03:44.936565+00:00
-- url     : https://prove2.me/submissions/7062096b-3384-4efc-a03e-eefcbc3076f1

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem solution (u v w : HElem) :
    det2 ⟨u.x + v.x, u.y + v.y, 0⟩ w = det2 u w + det2 v w := by
  unfold det2
  simp only [Int.add_mul]
  omega
