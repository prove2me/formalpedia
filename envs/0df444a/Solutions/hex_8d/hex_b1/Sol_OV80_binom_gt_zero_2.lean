-- Prove2me | solution 2 for OV80.binom_gt_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:15:18.204206+00:00
-- url     : https://prove2.me/submissions/49d51ce7-0691-4293-86da-63ae0c1a53bb

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM

open OV80

theorem solution (n k : Nat) (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp [binom, ih k' (by omega), ih (k' + 1) (by omega)]
