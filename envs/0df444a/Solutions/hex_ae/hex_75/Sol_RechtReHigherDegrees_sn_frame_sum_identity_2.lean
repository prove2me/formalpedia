-- Prove2me | solution 2 for RechtReHigherDegrees.sn_frame_sum_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:31:32.900675+00:00
-- url     : https://prove2.me/submissions/850c850b-f4fd-4651-8f18-745539c87784

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution (n lam mu : Int) (hmu : (n - 2) * mu = n - lam) :
    n * (lam - 1) + n * ((n - 2) * mu) = n * (n - 1) := by
  rw [hmu, ← Int.mul_add]
  congr 1; omega
