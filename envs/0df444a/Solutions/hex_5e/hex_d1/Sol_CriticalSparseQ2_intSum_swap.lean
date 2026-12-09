-- Prove2me | solution 1 for CriticalSparseQ2.intSum_swap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:30:44.688659+00:00
-- url     : https://prove2.me/submissions/6b3a12a3-132a-45ce-b3f1-9fd8078d10e6

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open CriticalSparseQ2

theorem solution : ∀ (m p : Nat) (F : Nat → Nat → Int),
    intSum m (fun i => intSum p (fun j => F i j)) =
    intSum p (fun j => intSum m (fun i => F i j)) := by
  intro m p F
  induction m with
  | zero =>
    simp only [intSum]
    induction p with
    | zero => rfl
    | succ p ih => simp only [intSum, ← ih]; ring
  | succ m ih =>
    simp only [intSum, ih]
    clear ih
    induction p with
    | zero => simp [intSum]
    | succ p ih => simp only [intSum, ← ih]; ring
