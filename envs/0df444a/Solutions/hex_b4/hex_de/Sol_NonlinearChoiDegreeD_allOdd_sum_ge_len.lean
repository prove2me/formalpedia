-- Prove2me | solution 1 for NonlinearChoiDegreeD.allOdd_sum_ge_len
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:14:40.421334+00:00
-- url     : https://prove2.me/submissions/5932183e-f68d-4789-9ff3-e406cff004b0

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution (xs : List Nat) (h : allOdd xs) : sumNat xs ≥ xs.length := by
  induction xs with
  | nil => simp [sumNat]
  | cons x tl ih =>
    rcases h with ⟨hx, htl⟩
    have hih := ih htl
    simp [sumNat]
    omega
