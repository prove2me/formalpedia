-- Prove2me | solution 1 for MechanismStoppingDualityCore.qMul_assoc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:04:38.209505+00:00
-- url     : https://prove2.me/submissions/6266bf73-4172-4132-811d-5766f479e4f9

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a b c : RatQ) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) := by
  simp only [qEq, qMul]; push_cast; simp only [Int.mul_assoc]
