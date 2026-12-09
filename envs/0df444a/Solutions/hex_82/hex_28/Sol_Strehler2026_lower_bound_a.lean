-- Prove2me | solution 1 for Strehler2026.lower_bound_a
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T09:32:45.358925+00:00
-- url     : https://prove2.me/submissions/96e5a42b-58d3-4a0f-b5e6-cfccc650250d

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Theorems.hex_0d.hex_16.Thm_Strehler2026_lower_bound
import Mathlib

open Strehler2026

theorem solution (n : ℕ) (hn : 2 ≤ n) (hs : ∃ k, Strehler2026.ReachIn k (Strehler2026.start n) (Strehler2026.goal n)) :
    n * (2 * n - 1) ≤ 3 * Strehler2026.a n := by
  have hmem : Strehler2026.a n ∈ {k | ReachIn k (start n) (goal n)} := Nat.sInf_mem hs
  exact lower_bound n (a n) hn hmem
