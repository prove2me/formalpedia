-- Prove2me | solution 1 for Erdos1056.chunk_41
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:17:54.74014+00:00
-- url     : https://prove2.me/submissions/0247159b-43eb-4e38-90f3-3122922a68ef

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 33199853 33505795, x) % 34614961 = 13086214 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
