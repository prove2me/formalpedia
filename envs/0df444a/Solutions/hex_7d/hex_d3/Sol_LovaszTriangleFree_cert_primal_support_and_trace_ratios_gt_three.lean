-- Prove2me | solution 1 for LovaszTriangleFree.cert_primal_support_and_trace_ratios_gt_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:44:26.941183+00:00
-- url     : https://prove2.me/submissions/87c31b61-620b-4fc4-8c7f-dfc82335a468

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G
open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution : checkQ40SupportAndRatio = true ∧
    (3 * 1000577 < 3006271) ∧
    (3006271 * 25000 < 75143 * 1000577) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
