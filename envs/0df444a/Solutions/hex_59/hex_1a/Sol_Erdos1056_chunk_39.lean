-- Prove2me | solution 1 for Erdos1056.chunk_39
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:17:39.657082+00:00
-- url     : https://prove2.me/submissions/ae16f61a-e8db-48fe-8b76-ad9552afa2e3

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 31102701 32151277, x) % 34614961 = 7439404 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
