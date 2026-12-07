-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.lastStructMap_eq_projectionToBase
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:43.788763+00:00
-- url     : https://prove2.me/submissions/a4ded2f7-cff9-48da-835b-0d4698dc05bf

import Mathlib
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open FunctorialResolution FunctorialResolution.EmbeddedResolution FunctorialResolution.EmbeddedResolution.SequenceOfBlowups
variable {X : Scheme.{u}}
theorem solution (s : SequenceOfBlowups X) : s.lastStructMap = s.projectionToBase s.length := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
