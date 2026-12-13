-- Prove2me | solution 1 for Erdos1056.chunk_42
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:17:55.143117+00:00
-- url     : https://prove2.me/submissions/a3115d47-f422-4518-b3f4-56f9011e3941

import Definitions.hex_5f.hex_9a.Def_Erdos1056
import Theorems.hex_b7.hex_74.Thm_Erdos1056_prodTree_Ico

open Finset

theorem solution : (∏ x ∈ Ico 33505795 34394462, x) % 34614961 = 1 := by
  rw [Erdos1056.prodTree_Ico 34614961 14 (by decide) (by decide)]
  decide +kernel
