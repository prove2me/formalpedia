-- Prove2me | solution 2 for GroundTheory.PAdicHodge.normInteger_eq_valued_integer
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:53.493716+00:00
-- url     : https://prove2.me/submissions/a49cbbb0-f639-425b-be58-2ea06a5e9540

import Mathlib
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open NNReal
variable (K : Type*) [NormedField K] [IsUltrametricDist K]
variable {K}
open scoped NormedField
theorem solution : normInteger K = Valued.integer K := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
