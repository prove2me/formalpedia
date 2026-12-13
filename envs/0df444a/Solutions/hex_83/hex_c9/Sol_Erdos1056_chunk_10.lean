-- Prove2me | solution 1 for Erdos1056.chunk_10
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:15:03.234869+00:00
-- url     : https://prove2.me/submissions/4227c2a2-bf1f-4655-8865-4cc9f3fcf0f8

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 5767104 6815680, x) % 34614961 = 3698276 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
