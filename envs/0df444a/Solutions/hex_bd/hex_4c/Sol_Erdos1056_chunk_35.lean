-- Prove2me | solution 1 for Erdos1056.chunk_35
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:11:58.28633+00:00
-- url     : https://prove2.me/submissions/ca820b62-f667-4ba2-af20-ce2047f3fb57

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 26908397 27956973, x) % 34614961 = 18149024 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
