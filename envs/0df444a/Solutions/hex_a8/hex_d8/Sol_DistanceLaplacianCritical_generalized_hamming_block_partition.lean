-- Prove2me | solution 1 for DistanceLaplacianCritical.generalized_hamming_block_partition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:09:26.047428+00:00
-- url     : https://prove2.me/submissions/18d11aa9-1122-4fcd-b2c2-eca4fb5c9dda

import Definitions.hex_0d.hex_05.Def_DistanceLaplacianCriticalCore_9QWB4V

open DistanceLaplacianCritical

theorem solution (d sumExcess N : Nat)
    (h : 2 ^ d + 2 ^ (d - 1) * sumExcess ≤ N) :
    2 ^ d + 2 ^ (d - 1) * sumExcess + (N - 2 ^ d - 2 ^ (d - 1) * sumExcess) = N := by
  omega
