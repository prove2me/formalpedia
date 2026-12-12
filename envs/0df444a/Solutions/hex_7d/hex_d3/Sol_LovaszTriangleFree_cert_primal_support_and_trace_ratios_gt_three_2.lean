-- Prove2me | solution 2 for LovaszTriangleFree.cert_primal_support_and_trace_ratios_gt_three
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:48:48.237081+00:00
-- url     : https://prove2.me/submissions/8e306c4e-6080-4dd4-8f5d-7133769a3f65

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution :
    checkQ40SupportAndRatio = true ∧
    (3 * 1000577 < 3006271) ∧
    (3006271 * 25000 < 75143 * 1000577) := by
  decide
