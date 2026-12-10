-- Prove2me | solution 1 for RechtReHigherDegrees.sn_frame_sum_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:29:19.540055+00:00
-- url     : https://prove2.me/submissions/b2d3cd6f-4403-45d7-9aad-3fc67f6787c0

import Mathlib
import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution (n lam mu : Int) (hmu : (n - 2) * mu = n - lam) :
    n * (lam - 1) + n * ((n - 2) * mu) = n * (n - 1) := by
  linear_combination n * hmu
