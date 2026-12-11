-- Prove2me | solution 1 for FiniteFreeAnticommutator.proj_U4_P2_P2_edge_sos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:40:40.6032+00:00
-- url     : https://prove2.me/submissions/8a0c5b3c-ade5-4a1e-a94f-c8aca292df4a

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution :
    let val : Int := 60 * 1 - 120 * (-4) + 24 * 16 + 16 * (-64) + 256
    val = 156 ∧ 0 < val := by
  intro val
  simp only [val]
  norm_num
