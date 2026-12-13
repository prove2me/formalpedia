-- Prove2me | solution 1 for Erdos1056.chunk_18
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:15:50.097468+00:00
-- url     : https://prove2.me/submissions/3aefca64-82d8-4fe5-8593-b90a064481ba

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 12733118 12800792, x) % 34614961 = 28753668 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
