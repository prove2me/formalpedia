-- Prove2me | solution 1 for Erdos1056.chunk_40
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:17:40.022152+00:00
-- url     : https://prove2.me/submissions/76fb90ce-979e-47b1-b0fc-fb293d1c5354

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 32151277 33199853, x) % 34614961 = 23426270 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
