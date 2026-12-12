-- Prove2me | solution 2 for SubtractionSolitonCore.shadow_period_congruences
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:56:51.331156+00:00
-- url     : https://prove2.me/submissions/170bfe21-121b-45a5-a5a9-005393d57ff4

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (b c : Nat) :
    (c + 1) - c = 1 ∧ (b + c) - c = b := by
  omega
