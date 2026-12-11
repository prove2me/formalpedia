-- Prove2me | solution 1 for HeisenbergDavenport.hpow_formula
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T15:02:38.293717+00:00
-- url     : https://prove2.me/submissions/1fa8de0c-cda1-4863-9b5c-787d79d6bb91

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport
theorem solution (k : Nat) (g : HElem) (n : Nat) :
    hpow k g n = ⟨(n : Int) * g.x, (n : Int) * g.y, (n : Int) * g.a⟩ := by
  induction n with
  | zero => simp [hpow, hone]
  | succ n ih =>
    simp only [hpow, ih, hmul, det2, HElem.mk.injEq]
    refine ⟨by grind, by grind, by grind⟩
