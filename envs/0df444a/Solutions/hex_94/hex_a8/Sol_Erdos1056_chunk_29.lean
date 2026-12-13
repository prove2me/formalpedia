-- Prove2me | solution 1 for Erdos1056.chunk_29
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:16:52.346018+00:00
-- url     : https://prove2.me/submissions/3fd8ace2-3d51-4fb6-ae37-577400d0b6af

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 21018128 22066704, x) % 34614961 = 22747593 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
