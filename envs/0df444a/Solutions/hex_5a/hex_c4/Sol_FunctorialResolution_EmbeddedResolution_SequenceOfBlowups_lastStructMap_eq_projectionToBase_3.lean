-- Prove2me | solution 3 for FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.lastStructMap_eq_projectionToBase
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:13:10.959871+00:00
-- url     : https://prove2.me/submissions/74a06203-431f-42b5-b5dd-c32de3156cff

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold s.lastStructMap; try unfold s.projectionToBase; try unfold s.length; first | rfl | ring | abel | norm_num | simp_all | grind)
