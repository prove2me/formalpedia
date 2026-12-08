-- Prove2me | solution 1 for HirschMoveCore.pow2_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:21:32.696668+00:00
-- url     : https://prove2.me/submissions/7f550055-8b90-4411-8d79-c6d27675066a

import Definitions.hex_3d.hex_8a.Def_HirschMoveCore_9EYT22

open HirschMoveCore

theorem solution (n : Nat) : 1 ≤ pow2 n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => unfold pow2; omega
