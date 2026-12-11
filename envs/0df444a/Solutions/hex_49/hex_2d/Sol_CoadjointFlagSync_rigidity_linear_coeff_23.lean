-- Prove2me | solution 1 for CoadjointFlagSync.rigidity_linear_coeff_23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:41:57.313663+00:00
-- url     : https://prove2.me/submissions/4e67e4f9-e5ce-4fbc-b482-ab86d9bb6657

import Mathlib

theorem solution (D1 D2 w12 w13 : Int) :
    8 * (w12 * D1) * (w13 * (D1 + D2))
      - 4 * (w12 * w12 * D1 * (D1 + D2) + w13 * w13 * (D1 + D2) * D1)
      = -4 * D1 * (D1 + D2) * ((w12 - w13) * (w12 - w13)) := by ring
