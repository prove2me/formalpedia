-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.sumRangeInt_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:54:34.930716+00:00
-- url     : https://prove2.me/submissions/87bb308d-8009-42f5-b5e4-e1cdf1c0679a

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {f g : Nat → Int} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    sumRangeInt f n = sumRangeInt g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRangeInt]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]
