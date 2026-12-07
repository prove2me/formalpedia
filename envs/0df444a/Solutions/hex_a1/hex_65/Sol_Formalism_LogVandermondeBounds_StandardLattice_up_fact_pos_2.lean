-- Prove2me | solution 2 for Formalism.LogVandermondeBounds.StandardLattice.up_fact_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:50:27.22541+00:00
-- url     : https://prove2.me/submissions/c31ae19c-46a2-4806-b8ff-d8cec7385ca8

import Definitions.hex_ae.hex_82.Def_Formalism_LogVandermondeBounds_UpperPlace
import Definitions.hex_a3.hex_9e.Def_Formalism_LogVandermondeBounds_LogVandermondeProofs_UpperPlaceHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LogVandermondeBounds Formalism.LogVandermondeBounds.StandardLattice
open Finset
theorem solution (N : ℕ) : 0 < ∏ i ∈ range N, ((i.factorial : ℕ) : ℝ) := by 
  first | positivity | simp
