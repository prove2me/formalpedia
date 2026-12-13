-- Prove2me | solution 1 for Erdos1056.chunk_04
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:14:31.495899+00:00
-- url     : https://prove2.me/submissions/23cec1e5-0594-47a4-a8f5-705fe93af66a

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 2168221 3216797, x) % 34614961 = 5309217 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
