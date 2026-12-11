-- Prove2me | solution 1 for QuantumCRNT.T36_ring_speedup_threshold_certificate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:41:44.171061+00:00
-- url     : https://prove2.me/submissions/92075a94-5181-40f6-91f3-e39172a435f7

import Mathlib.Tactic.NormNum

theorem solution :
    (16 * 135 * 135 : Int) < 35 * 100 * 100 := by norm_num
