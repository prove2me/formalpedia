-- Prove2me | solution 2 for GlobalTheory.Honda.unitFix_sq_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:44.946092+00:00
-- url     : https://prove2.me/submissions/bdda5cc4-e0ff-4b13-acd0-d9e78b12177c

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_29.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormPowSubPowLtOne
import Definitions.hex_51.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitSolutionTwistedFrobeniusSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Honda
theorem solution {K : Type} [NormedField K] (σ : K →+* K) (x : K) : (σ ^ 2) x = σ (σ x) := by 
  rfl
