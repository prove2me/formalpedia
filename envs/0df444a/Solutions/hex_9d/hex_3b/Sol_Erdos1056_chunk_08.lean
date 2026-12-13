-- Prove2me | solution 1 for Erdos1056.chunk_08
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:15:02.888698+00:00
-- url     : https://prove2.me/submissions/0d022bc9-cdf1-4870-8991-d3a6744afa4f

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 4448850 5497426, x) % 34614961 = 8195138 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
