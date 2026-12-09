-- Prove2me | solution 1 for CriticalSparseQ2.intSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:28:27.416233+00:00
-- url     : https://prove2.me/submissions/24e304a8-4605-411e-94d0-42ceaca196da

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open CriticalSparseQ2

theorem solution : ∀ (m : Nat) (f : Nat → Int),
    (∀ k, k < m → f k = 0) → intSum m f = 0 := by
  intro m f h
  induction m with
  | zero => simp [intSum]
  | succ m ih =>
    simp only [intSum]
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]
    rfl
