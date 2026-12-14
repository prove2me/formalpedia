-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.totalSpaceToBase_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:04.071907+00:00
-- url     : https://prove2.me/submissions/19f7d6e0-c7a7-4afb-93ae-66fe21e1189a

import Mathlib
import Definitions.hex_83.hex_52.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupCoproduct
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_81.hex_31.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_AffineResolutionConditions
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_db.hex_15.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_CentersLieOverSingularLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData
variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
  (S : AffineSpacePrincipalizationData k Y pY)
theorem solution : S.totalSpaceToBase 0 = S.totalSpaceZeroIso.hom := by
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
  | (try unfold S.totalSpaceToBase; try unfold S.totalSpaceZeroIso.hom; first | rfl | simp_all | ring | omega | grind | aesop)
