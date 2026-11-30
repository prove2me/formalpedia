-- Prove2me | solution 1 for SoberonConvexBody.EllipsoidScalar.root_sq_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:04:11.601388+00:00
-- url     : https://prove2.me/submissions/a44dd61b-2d7d-40ff-9639-622b0bc86ef5

import Mathlib
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar
import Theorems.hex_9b.hex_84.Thm_SoberonConvexBody_EllipsoidScalar_positiveRoot_equation
import Theorems.hex_b3.hex_b2.Thm_SoberonConvexBody_EllipsoidScalar_root_bounds

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar
namespace SoberonConvexBody.EllipsoidScalar
theorem _root_.solution (a b c d : Real) (hd : 0 ≤ d) (hsmall : d ≤ 1/100)
    (ha : |a-1| ≤ d) (hb : |b| ≤ d) (hc0 : 0 ≤ c) (hc : c ≤ d^2) :
    |positiveRoot a b c ^ 2 - 1| ≤ 9*d ∧
      |positiveRoot a b c - 1| ≤ 9*d := by
  let rho := positiveRoot a b c
  obtain ⟨hrlo, hrhi⟩ := root_bounds a b c d hd hsmall ha hb hc0 hc
  change 1/2 ≤ rho at hrlo
  change rho ≤ 2 at hrhi
  have hr0 : 0 ≤ rho := by linarith
  have hr2 : rho^2 ≤ 4 := by nlinarith
  have ha' := abs_le.mp ha
  have hdsq : d^2 ≤ d := by
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hsmall)]
  have heq := positiveRoot_equation a b c (by linarith : 0 < a) (by linarith : c < 1)
  change a*rho^2+2*b*rho+c=1 at heq
  have hid : rho^2-1 = -(a-1)*rho^2 - 2*b*rho-c := by nlinarith
  have hterm1 : |-(a-1)*rho^2| ≤ 4*d := by
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg rho)]
    have h := mul_le_mul ha hr2 (sq_nonneg rho) hd
    nlinarith
  have hterm2 : |2*b*rho| ≤ 4*d := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr0]
    norm_num
    have h := mul_le_mul hb hrhi hr0 hd
    nlinarith
  have hx : |rho^2-1| ≤ 9*d := by
    have h1 := abs_le.mp hterm1
    have h2 := abs_le.mp hterm2
    rw [hid, abs_le]
    constructor <;> linarith [h1, h2, hc0, hc, hdsq]
  refine ⟨hx, ?_⟩
  have hid2 : rho^2-1 = (rho-1)*(rho+1) := by ring
  have hmul : |rho-1| ≤ |rho-1| * (rho+1) := by
    nlinarith [mul_nonneg (abs_nonneg (rho-1)) hr0]
  have heabs : |rho^2-1| = |rho-1| * (rho+1) := by
    rw [hid2, abs_mul, abs_of_nonneg (by linarith : 0 ≤ rho+1)]
  linarith [hmul, heabs, hx]
end SoberonConvexBody.EllipsoidScalar
