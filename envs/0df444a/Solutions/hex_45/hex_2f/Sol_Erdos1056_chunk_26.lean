-- Prove2me | solution 1 for Erdos1056.chunk_26
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:16:37.150296+00:00
-- url     : https://prove2.me/submissions/d4da012e-98a6-4139-8635-639c863ab440

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 19833387 19897412, x) % 34614961 = 29063857 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
