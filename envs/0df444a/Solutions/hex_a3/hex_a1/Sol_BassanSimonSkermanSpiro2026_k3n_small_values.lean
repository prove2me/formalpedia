-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.k3n_small_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:38:08.154893+00:00
-- url     : https://prove2.me/submissions/c323a3eb-6e3e-44df-a8aa-fa90a1032778

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib
open BassanSimonSkermanSpiro2026

set_option maxRecDepth 100000 in
theorem solution : conductance (K3Rest 4) = 1 ∧ conductance (K3Rest 7) = 3 / 5 ∧ conductance (K3Rest 10) = 11 / 19 := by
  unfold conductance properSets condSet edgesBetween vol; decide +kernel
