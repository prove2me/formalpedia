-- Prove2me | solution 1 for Erdos1056.chunk_00
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:14:31.294409+00:00
-- url     : https://prove2.me/submissions/c853b1e8-7269-4e3f-ba2a-8c48868d6234

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 1 45567, x) % 34614961 = 33919633 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
