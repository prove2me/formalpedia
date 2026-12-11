-- Prove2me | solution 1 for SchurWeylQmc.qutrit_bipartite_collapse_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:08:08.769335+00:00
-- url     : https://prove2.me/submissions/7256d702-107b-4c63-aa6a-5e28b64458e9

import Mathlib.Tactic

theorem solution (a b : Int) (_hab : a ≥ b) (hb : b ≥ 1) :
    min a (2 * b) = b ↔ a = b := by
  omega
