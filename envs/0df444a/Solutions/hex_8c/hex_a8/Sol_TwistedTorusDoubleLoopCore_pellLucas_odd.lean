-- Prove2me | solution 1 for TwistedTorusDoubleLoopCore.pellLucas_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:38:08.646924+00:00
-- url     : https://prove2.me/submissions/f9cb99d7-b1f9-4976-9f7f-780f859760cf

import Definitions.hex_57.hex_29.Def_TwistedTorusDoubleLoopCore_84ERQW

open TwistedTorusDoubleLoopCore

theorem solution (r : Nat) : pellLucas r % 2 = 1 := by
  match r with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    have ih := solution k
    simp only [pellLucas]
    omega
