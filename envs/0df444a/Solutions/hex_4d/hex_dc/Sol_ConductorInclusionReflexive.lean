-- Prove2me | solution 1 for ConductorInclusionReflexive
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T15:49:48.018756+00:00
-- url     : https://prove2.me/submissions/e321bc9e-41d0-4307-a5d5-01240545da41

import Mathlib

theorem solution (S : Int → Prop) : ∀ n : Int, S n → S n := by
  intro n hn
  exact hn
