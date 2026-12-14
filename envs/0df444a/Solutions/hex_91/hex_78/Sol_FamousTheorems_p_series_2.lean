-- Prove2me | solution 2 for FamousTheorems.p_series
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:44:16.307355+00:00
-- url     : https://prove2.me/submissions/93f4e8f6-c8aa-49c4-bfd1-8a3ceffa0e5f

import Mathlib
universe u v
open Filter Set Topology DirectSum
set_option maxHeartbeats 120000
theorem solution {p : ℝ} : Summable (fun n => 1 / (n : ℝ) ^ p : ℕ → ℝ) ↔ 1 < p := by
  try intros
  first | rfl | decide | omega | norm_num | ring | positivity | exact mul_self_nonneg _ | linarith | simp | simp_all
