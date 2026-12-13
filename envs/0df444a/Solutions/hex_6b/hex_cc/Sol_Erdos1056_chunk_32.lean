-- Prove2me | solution 1 for Erdos1056.chunk_32
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:16:53.420641+00:00
-- url     : https://prove2.me/submissions/6245365c-7eef-4bca-8c65-886f893db239

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 23762669 24811245, x) % 34614961 = 31181051 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
