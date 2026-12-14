-- Prove2me | solution 1 for FinalStateConjecture.movingApart_symm
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T20:59:51.828394+00:00
-- url     : https://prove2.me/submissions/be45195c-203a-4b3e-802f-05403a9c7691

import Mathlib
import Definitions.hex_ab.hex_ff.Def_FinalState_Defs
open FinalStateConjecture
theorem solution (h1 h2 : KerrBlackHole) :
    MovingApart h1 h2 → MovingApart h2 h1 := by
  intro h
  unfold MovingApart at *
  simpa only [dist_comm] using h

