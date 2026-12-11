-- Prove2me | solution 1 for HeisenbergDavenport.hmul_one_right
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:01:27.78464+00:00
-- url     : https://prove2.me/submissions/800d8129-4a2f-4eff-a07c-bf88c5a9da0e

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (k : Nat) (u : HElem) : hmul k u hone = u := by
  first
    | (unfold pInt; omega)
    | (have h : 2 * inv2 k = 1 + pInt k := by unfold inv2 pInt; omega
       rw [h, Int.add_emod_self])
    | (unfold det2; grind)
    | (cases u; simp only [hmul, hone, det2, HElem.mk.injEq]; refine ⟨by omega, by omega, by grind⟩)
    | (cases u; cases v; cases w; simp only [hmul, det2, HElem.mk.injEq]; refine ⟨by omega, by omega, by grind⟩)
    | (cases u; simp only [hmul, hone, det2]; grind)
