-- Prove2me | solution 1 for NevoPeevaHallEngine.finSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:53:14.837259+00:00
-- url     : https://prove2.me/submissions/aeb1003f-7237-4840-8b7c-cc31f722bc05

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution : ∀ (m : Nat), finSum m (fun _ => 0) = 0 := by
  intro m
  induction m with
  | zero => rfl
  | succ k ih => simp only [finSum]; rw [ih]; rfl
