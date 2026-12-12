-- Prove2me | solution 1 for OV99.dot3_neg_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:58:21.304158+00:00
-- url     : https://prove2.me/submissions/6224256b-c34d-4ad3-b0a0-335f1dcbc22b

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (a b : Vec3) : dot3 a (Vec3.neg b) = -(dot3 a b) := by
  rcases a with ⟨ax, ay, az⟩; rcases b with ⟨bx, by_, bz⟩
  simp only [Vec3.neg, dot3, Int.mul_neg]; omega
