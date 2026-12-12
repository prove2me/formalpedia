-- Prove2me | solution 2 for C89cBilinearRefinement.xorFirsts_xorPairs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:28:40.746133+00:00
-- url     : https://prove2.me/submissions/0a841b83-bbb9-4bae-87d3-bcd9b278f766

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    ∀ (ps1 ps2 : List (Bool × Bool)),
      ps1.length = ps2.length →
      xorFirsts (xorPairs ps1 ps2) = xor (xorFirsts ps1) (xorFirsts ps2)
  | [], [], _ => rfl
  | (a1, _) :: r1, (a2, _) :: r2, hlen => by
    simp only [xorPairs, xorFirsts, solution r1 r2 (Nat.succ.inj hlen)]
    cases a1 <;> cases a2 <;> cases xorFirsts r1 <;> cases xorFirsts r2 <;> rfl
