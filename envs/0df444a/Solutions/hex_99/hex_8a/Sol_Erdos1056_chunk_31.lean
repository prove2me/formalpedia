-- Prove2me | solution 1 for Erdos1056.chunk_31
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:16:52.641619+00:00
-- url     : https://prove2.me/submissions/6af32b62-5711-484a-96ba-9cd7273da011

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 23115280 23762669, x) % 34614961 = 8665458 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
