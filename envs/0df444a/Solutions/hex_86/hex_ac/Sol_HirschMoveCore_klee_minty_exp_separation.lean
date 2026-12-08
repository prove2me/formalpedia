-- Prove2me | solution 1 for HirschMoveCore.klee_minty_exp_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:22:39.183939+00:00
-- url     : https://prove2.me/submissions/0cfa07a0-18b3-4fa8-8c2d-1e54b99d08b2

import Definitions.hex_3d.hex_8a.Def_HirschMoveCore_9EYT22

open HirschMoveCore

theorem solution (d : Nat) (hd : 2 ≤ d) :
    d + 1 < pow2 d := by
  induction d with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => decide
      | succ k =>
        have hprev : k + 2 + 1 < pow2 (k + 2) := ih (by omega)
        change k + 3 + 1 < 2 * pow2 (k + 2)
        omega
