-- Prove2me | solution 1 for DualChowExtensions.quad_expand_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:10:07.582605+00:00
-- url     : https://prove2.me/submissions/ead283ca-f68a-43c7-a9fc-29f2c050aaad

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open DualChowExtensions

theorem solution (a0 a1 a2 a3 s1 s2 s3 t0 t1 t2 t3 x0 x1 x2 x3 : Int) :
    (a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3) * (a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3)
      - (s1 * x1 + s2 * x2 + s3 * x3) * (t0 * x0 + t1 * x1 + t2 * x2 + t3 * x3)
    = (a0 * a0) * (x0 * x0)
      + (2 * a0 * a1 - s1 * t0) * (x0 * x1)
      + (2 * a0 * a2 - s2 * t0) * (x0 * x2)
      + (2 * a0 * a3 - s3 * t0) * (x0 * x3)
      + (a1 * a1 - s1 * t1) * (x1 * x1)
      + (2 * a1 * a2 - s1 * t2 - s2 * t1) * (x1 * x2)
      + (2 * a1 * a3 - s1 * t3 - s3 * t1) * (x1 * x3)
      + (a2 * a2 - s2 * t2) * (x2 * x2)
      + (2 * a2 * a3 - s2 * t3 - s3 * t2) * (x2 * x3)
      + (a3 * a3 - s3 * t3) * (x3 * x3) := by ring
