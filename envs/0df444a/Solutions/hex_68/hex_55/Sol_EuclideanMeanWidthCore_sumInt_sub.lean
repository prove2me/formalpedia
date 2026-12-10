-- Prove2me | solution 1 for EuclideanMeanWidthCore.sumInt_sub
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:54:42.275943+00:00
-- url     : https://prove2.me/submissions/1a1708e9-f893-41c5-a46b-56b0d0073281

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem solution (n : Nat) (f g : Fin n → Int) :
    sumInt n (fun i => f i - g i) = sumInt n f - sumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
           (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega
