-- Prove2me | solution 1 for Erdos1056.chunk_05
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:14:31.479614+00:00
-- url     : https://prove2.me/submissions/05138526-8499-47af-abf9-46c35ba7a7a2

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 3216797 3439000, x) % 34614961 = 15219198 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
