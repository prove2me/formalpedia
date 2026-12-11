-- Prove2me | solution 1 for ReinhartNDL.bmax_two_epsilon_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:42:05.728116+00:00
-- url     : https://prove2.me/submissions/8ceaae46-559d-441b-8dce-400a95db47dd

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem solution (q e b : Int)
    (h : (q - e) * (q - b) ≤ e * q) :
    q * q - (q - e) * b ≤ 2 * (e * q) := by
  have hid : q * q - (q - e) * b = (q - e) * (q - b) + e * q := by
    rw [Int.mul_sub (q - e) q b, Int.sub_mul q e q]
    omega
  omega
