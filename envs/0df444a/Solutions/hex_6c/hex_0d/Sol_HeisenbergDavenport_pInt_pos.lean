-- Prove2me | solution 1 for HeisenbergDavenport.pInt_pos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:01:20.32879+00:00
-- url     : https://prove2.me/submissions/2a7b2627-b18b-4dc6-b998-fd9d3390fe64

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (k : Nat) : 0 < pInt k := by
  first
    | (unfold pInt; omega)
    | (have h : 2 * inv2 k = 1 + pInt k := by unfold inv2 pInt; omega
       rw [h, Int.add_emod_self])
    | (unfold det2; grind)
    | (cases u; simp only [hmul, hone, det2, HElem.mk.injEq]; refine ⟨by omega, by omega, by grind⟩)
    | (cases u; cases v; cases w; simp only [hmul, det2, HElem.mk.injEq]; refine ⟨by omega, by omega, by grind⟩)
    | (cases u; simp only [hmul, hone, det2]; grind)
