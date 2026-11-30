-- Prove2me | solution 1 for SoberonConvexBody.EllipsoidScalar.positiveRoot_equation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:55:22.307538+00:00
-- url     : https://prove2.me/submissions/9dc3dcf5-5293-47d9-852c-3a7115291b4c

import Mathlib
import Definitions.hex_a5.hex_bb.Def_SoberonConvexBody_EllipsoidScalar

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.EllipsoidScalar
namespace SoberonConvexBody.EllipsoidScalar
theorem _root_.solution (a b c : Real) (ha : 0 < a) (hc : c < 1) :
    a * positiveRoot a b c ^ 2 + 2*b*positiveRoot a b c+c=1 := by
  have hdisc : 0 ≤ b^2+a*(1-c) := by
    have hp : 0 < a*(1-c) := mul_pos ha (by linarith)
    positivity
  have hs := Real.sq_sqrt hdisc
  have hm : a * positiveRoot a b c + b = Real.sqrt (b^2+a*(1-c)) := by
    unfold positiveRoot
    field_simp [ha.ne']
    ring
  have hs' : (a * positiveRoot a b c + b)^2 = b^2+a*(1-c) := by
    rw [hm]
    exact hs
  have hp : a * (a * positiveRoot a b c ^ 2 + 2*b*positiveRoot a b c+c-1) = 0 := by
    nlinarith [hs']
  have hz := (mul_eq_zero.mp hp).resolve_left ha.ne'
  linarith
end SoberonConvexBody.EllipsoidScalar
