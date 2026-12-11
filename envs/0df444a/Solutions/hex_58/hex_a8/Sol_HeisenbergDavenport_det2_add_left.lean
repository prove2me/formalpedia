-- Prove2me | solution 1 for HeisenbergDavenport.det2_add_left
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:01:24.141011+00:00
-- url     : https://prove2.me/submissions/654fe472-fcd2-475c-912f-88c68c6abdc5

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (u v w : HElem) :
    det2 ⟨u.x + v.x, u.y + v.y, 0⟩ w = det2 u w + det2 v w := by
  first
    | (unfold pInt; omega)
    | (have h : 2 * inv2 k = 1 + pInt k := by unfold inv2 pInt; omega
       rw [h, Int.add_emod_self])
    | (unfold det2; grind)
    | (cases u; simp only [hmul, hone, det2, HElem.mk.injEq]; refine ⟨by omega, by omega, by grind⟩)
    | (cases u; cases v; cases w; simp only [hmul, det2, HElem.mk.injEq]; refine ⟨by omega, by omega, by grind⟩)
    | (cases u; simp only [hmul, hone, det2]; grind)
