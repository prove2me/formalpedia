-- Prove2me | solution 1 for EuclideanMeanWidthCore.polygon_perimeter_contraction_and_scaling_any_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:59:02.455117+00:00
-- url     : https://prove2.me/submissions/a4791c9b-0ab3-49fa-8247-606550cbc222

import Mathlib.Tactic
import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem solution (n : Nat) (l l' : Fin n → Int) (c : Int)
    (hcontract : ∀ i, l' i ≤ l i) :
    (sumInt n l' ≤ sumInt n l) ∧
    (sumInt n (fun i => c * l i) = c * sumInt n l) := by
  induction n with
  | zero => simp [sumInt]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (fun i => l ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => l' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hcontract _)
    simp only [sumInt]
    refine ⟨?_, ?_⟩
    · have := hcontract ⟨m, Nat.lt_succ_self m⟩
      omega
    · rw [h2]; ring
