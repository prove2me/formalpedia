-- Prove2me | solution 1 for Erdos1056.chunk_19
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:15:50.440129+00:00
-- url     : https://prove2.me/submissions/d1104f6f-21a1-40f5-a2a4-6ba8500f6ab6

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 12800792 13849368, x) % 34614961 = 19840110 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
