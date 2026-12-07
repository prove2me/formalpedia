-- Prove2me | solution 2 for GroundTheory.PAdicHodge.FrobeniusLift.coeff_phi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:43:16.513552+00:00
-- url     : https://prove2.me/submissions/2011f62e-0cfb-453b-a93b-4cf125e2a49e

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.FrobeniusLift
variable {F : FrobeniusLift K}
variable {ρ : ℝ}
theorem solution (f : Robba K) : (F.phi f).coeff = F.phiSeq f.coeff := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
