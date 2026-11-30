-- Prove2me | solution 1 for SoberonConvexBody.EllipsoidScalar.sqrt_discriminant_gt_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:55:22.787139+00:00
-- url     : https://prove2.me/submissions/ca908eed-7a41-4ad0-8edb-8ebb6c126b35

import Mathlib
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar
namespace SoberonConvexBody.EllipsoidScalar
theorem _root_.solution (a b c : Real) (ha : 0 < a) (hc : c < 1) :
    |b| < Real.sqrt (b^2+a*(1-c)) := by
  have hp : 0 < a*(1-c) := mul_pos ha (by linarith)
  have hdisc : 0 ≤ b^2+a*(1-c) := by positivity
  have hsq := Real.sq_sqrt hdisc
  have hn := Real.sqrt_nonneg (b^2+a*(1-c))
  have hb := sq_abs b
  nlinarith [abs_nonneg b]
end SoberonConvexBody.EllipsoidScalar
