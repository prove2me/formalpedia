-- Prove2me | solution 1 for Erdos1056.chunk_15
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:15:33.87423+00:00
-- url     : https://prove2.me/submissions/f3c37f3d-2a38-4143-9c81-62caaf2bce0a

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 11009984 11242337, x) % 34614961 = 14186767 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
