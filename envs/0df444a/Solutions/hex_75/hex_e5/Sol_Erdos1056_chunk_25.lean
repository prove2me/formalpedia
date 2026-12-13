-- Prove2me | solution 1 for Erdos1056.chunk_25
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:16:21.60235+00:00
-- url     : https://prove2.me/submissions/a3a2af51-d315-4a15-87e9-c4212b8c4934

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 18784811 19833387, x) % 34614961 = 2296037 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
