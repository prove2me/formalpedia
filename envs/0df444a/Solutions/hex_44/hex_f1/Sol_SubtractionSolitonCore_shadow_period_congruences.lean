-- Prove2me | solution 1 for SubtractionSolitonCore.shadow_period_congruences
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:55:50.216949+00:00
-- url     : https://prove2.me/submissions/01a6a2a9-c369-4d05-9c6c-02f4257fbff4

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Push
import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (b c : Nat) :
    (c + 1) - c = 1 ∧ (b + c) - c = b := by omega
