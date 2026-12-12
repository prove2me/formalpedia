-- Prove2me | solution 1 for ImmanantMatching.ffStep2_pair_eq_ffInt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:51:37.834111+00:00
-- url     : https://prove2.me/submissions/fb3acd8f-228d-45d6-85c0-f53d4d0c81a2

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.IntervalCases
import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (n : Int) : ∀ k : Nat,
    ffStep2 n k * ffStep2 (n - 1) k = ffInt n (2 * k) := by
  intro k
  induction k with
  | zero => simp [ffStep2, ffInt]
  | succ k ih =>
    have h : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [h]
    simp only [ffStep2, ffInt]
    push_cast
    calc _ = (ffStep2 n k * ffStep2 (n - 1) k) * ((n - 2 * k) * (n - 1 - 2 * k)) := by ring
      _ = _ := by rw [ih]; ring
