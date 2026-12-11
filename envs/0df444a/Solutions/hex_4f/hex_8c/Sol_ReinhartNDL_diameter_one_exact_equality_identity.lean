-- Prove2me | solution 1 for ReinhartNDL.diameter_one_exact_equality_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:39:41.143471+00:00
-- url     : https://prove2.me/submissions/051a2e08-084d-4c0d-9e88-bbd7df44d8b7

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem solution (n : Int) :
    2 * 1 * (n - 1) + 2 * 1 = n * (1 + 1) := by
  omega
