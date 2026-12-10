-- Prove2me | solution 1 for EuclideanMeanWidthCore.maxFin_le_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:57:45.095219+00:00
-- url     : https://prove2.me/submissions/33700427-53e9-47db-a93c-f63283ef8c37

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem solution (n : Nat) (f : Fin (n + 1) → Int) (B : Int) (h : ∀ i, f i ≤ B) :
    maxFin n f ≤ B := by
  induction n with
  | zero => exact h ⟨0, Nat.zero_lt_one⟩
  | succ m ih =>
    simp only [maxFin]
    have h1 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _)
    have h2 := h ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    omega
