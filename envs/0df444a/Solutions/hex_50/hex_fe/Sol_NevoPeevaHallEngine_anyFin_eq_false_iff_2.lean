-- Prove2me | solution 2 for NevoPeevaHallEngine.anyFin_eq_false_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:54:28.963621+00:00
-- url     : https://prove2.me/submissions/8e0becde-a552-4d46-b04c-ec688310c348

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_e0.hex_ec.Thm_NevoPeevaHallEngine_anyFin_eq_true_iff

open NevoPeevaHallEngine

theorem solution (n : Nat) (p : Fin n → Bool) :
    anyFin n p = false ↔ ∀ i : Fin n, p i = false := by
  constructor
  · intro hf i
    cases hpi : p i with
    | false => rfl
    | true =>
        have ht : anyFin n p = true := (anyFin_eq_true_iff n p).mpr ⟨i, hpi⟩
        rw [hf] at ht; cases ht
  · intro hall
    cases ha : anyFin n p with
    | false => rfl
    | true =>
        obtain ⟨i, hi⟩ := (anyFin_eq_true_iff n p).mp ha
        rw [hall i] at hi; cases hi
