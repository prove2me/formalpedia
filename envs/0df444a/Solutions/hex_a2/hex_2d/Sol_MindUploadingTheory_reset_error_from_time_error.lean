-- Prove2me | solution 1 for MindUploadingTheory.reset_error_from_time_error
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:11:12.325967+00:00
-- url     : https://prove2.me/submissions/09a45dc4-48d4-4652-8f6e-e16faa11dacd

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Algebra.Order.Field.Basic

set_option linter.unusedVariables false in
theorem solution
    {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (x z : ℝ → X) (R : X → Y)
    (LR V ε η t s : ℝ)
    (hLR : 0 ≤ LR) (hV : 0 ≤ V) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hR : ∀ a b : X, dist (R a) (R b) ≤ LR * dist a b)
    (hspeed : dist (x s) (x t) ≤ V * |s - t|)
    (hstate : dist (z s) (x s) ≤ ε) (htime : |s - t| ≤ η) :
    dist (R (z s)) (R (x t)) ≤ LR * (ε + V * η) := by
  apply (hR _ _).trans
  apply mul_le_mul_of_nonneg_left _ hLR
  apply (dist_triangle (z s) (x s) (x t)).trans
  exact add_le_add hstate (hspeed.trans (mul_le_mul_of_nonneg_left htime hV))
