-- Prove2me | solution 1 for SoberonConvexBody.EllipsoidScalar.quadratic_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:01:40.342025+00:00
-- url     : https://prove2.me/submissions/4dfce0e9-f13a-41c9-907c-a0ab572c1c4d

import Mathlib
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Theorems.hex_77.hex_0f.Thm_SoberonConvexBody_EllipsoidScalar_sqrt_discriminant_gt_abs
import Theorems.hex_9b.hex_84.Thm_SoberonConvexBody_EllipsoidScalar_positiveRoot_equation

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar
namespace SoberonConvexBody.EllipsoidScalar
theorem _root_.solution (a b c r : Real) (ha : 0 < a) (hc : c < 1)
    (hr : 0 ≤ r) :
    a*r^2+2*b*r+c ≤ 1 ↔ r ≤ positiveRoot a b c := by
  let rho := positiveRoot a b c
  have heq := positiveRoot_equation a b c ha hc
  change a*rho^2+2*b*rho+c=1 at heq
  have hs : a*rho+b=Real.sqrt (b^2+a*(1-c)) := by
    dsimp [rho,positiveRoot]
    field_simp [ha.ne']
    ring
  have hdisc := sqrt_discriminant_gt_abs a b c ha hc
  have hb := neg_abs_le b
  have hfac : 0 < a*r+a*rho+2*b := by
    have hmul := mul_nonneg (le_of_lt ha) hr
    nlinarith
  have hfactor : a*r^2+2*b*r+c-1 = (r-rho)*(a*r+a*rho+2*b) := by
    nlinarith [heq]
  constructor
  · intro h
    by_contra hn
    have hp : 0 < (r-rho)*(a*r+a*rho+2*b) :=
      mul_pos (by linarith) hfac
    linarith
  · intro h
    have hp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (le_of_lt hfac)
    linarith
end SoberonConvexBody.EllipsoidScalar
