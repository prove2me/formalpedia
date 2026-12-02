-- Prove2me | solution 1 for BsdL0ConductorInclusionTheorem
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:51:12.544727+00:00
-- url     : https://prove2.me/submissions/33afcdeb-9491-44db-87c5-26cf608bea6e

import Mathlib.Data.Int.Basic
set_option autoImplicit false

theorem solution (S : Int -> Prop) :
    (forall n : Int, S n -> S n) := by
  intro n hn
  exact hn
