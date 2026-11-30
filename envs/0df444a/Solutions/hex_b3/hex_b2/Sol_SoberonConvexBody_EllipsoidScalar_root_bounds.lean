-- Prove2me | solution 1 for SoberonConvexBody.EllipsoidScalar.root_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:03:12.261081+00:00
-- url     : https://prove2.me/submissions/a4d64750-70ab-40a5-ab0f-ee892a83e4dd

import Mathlib
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Theorems.hex_96.hex_22.Thm_SoberonConvexBody_EllipsoidScalar_quadratic_le_iff

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar
namespace SoberonConvexBody.EllipsoidScalar
theorem _root_.solution (a b c d : Real) (hd : 0 ≤ d) (hsmall : d ≤ 1/100)
    (ha : |a-1| ≤ d) (hb : |b| ≤ d) (hc0 : 0 ≤ c) (hc : c ≤ d^2) :
    1/2 ≤ positiveRoot a b c ∧ positiveRoot a b c ≤ 2 := by
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hdsq : d^2 ≤ 1/10000 := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hsmall)]
  have hap : 0 < a := by linarith
  have hclt : c < 1 := by linarith
  constructor
  · apply (quadratic_le_iff a b c (1/2) hap hclt (by norm_num)).mp
    nlinarith
  · have hnot : ¬ 2 ≤ positiveRoot a b c := by
      intro h
      have he := (quadratic_le_iff a b c 2 hap hclt (by norm_num)).mpr h
      nlinarith
    exact le_of_lt (lt_of_not_ge hnot)
end SoberonConvexBody.EllipsoidScalar
