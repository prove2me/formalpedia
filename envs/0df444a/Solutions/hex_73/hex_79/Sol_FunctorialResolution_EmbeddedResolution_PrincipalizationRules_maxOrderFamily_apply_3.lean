-- Prove2me | solution 3 for FunctorialResolution.EmbeddedResolution.PrincipalizationRules.maxOrderFamily_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:49.352021+00:00
-- url     : https://prove2.me/submissions/ab868fbf-056c-4a9c-b747-4203e313592a

import Mathlib
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.PrincipalizationRules
theorem solution (B : PrincipalizationRules.{u}) (A : PrincipalizationAssignment.{u})
    (T : MarkedIdealWithBoundary.{u}) :
    B.maxOrderFamily A T = B.maxOrderRed T (fun S _ => A S) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold B.maxOrderFamily; try unfold B.maxOrderRed; first | rfl | simp_all | ring | omega | grind | aesop)
