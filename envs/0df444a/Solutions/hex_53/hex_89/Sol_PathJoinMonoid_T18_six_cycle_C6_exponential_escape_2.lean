-- Prove2me | solution 2 for PathJoinMonoid.T18_six_cycle_C6_exponential_escape
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T15:33:00.732652+00:00
-- url     : https://prove2.me/submissions/5d6c6669-1bd6-4185-9a2d-08c88ce22df1

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open PathJoinMonoid

theorem solution (k : Nat) :
    mpow ⟨-4, 0, 0, -1⟩ k = ⟨neg4pow k, 0, 0, neg1pow k⟩ := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [mpow, ih, mul, neg4pow, neg1pow]
    congr 1 <;> ring
