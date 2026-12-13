-- Prove2me | solution 1 for Erdos1056.chunk_37
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:17:24.31756+00:00
-- url     : https://prove2.me/submissions/06594755-e31e-4cdf-b72c-be807e1a8f13

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 29005549 30054125, x) % 34614961 = 33759286 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
