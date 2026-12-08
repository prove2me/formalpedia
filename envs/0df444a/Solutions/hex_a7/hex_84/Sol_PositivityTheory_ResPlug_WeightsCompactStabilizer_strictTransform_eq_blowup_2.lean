-- Prove2me | solution 2 for PositivityTheory.ResPlug.WeightsCompactStabilizer.strictTransform_eq_blowup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:56:27.02148+00:00
-- url     : https://prove2.me/submissions/5f7cb94f-0562-4e95-a629-7b3cf6cb8e72

import Mathlib
import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_f3.hex_3f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_TransformedBoundaryComponents
import Definitions.hex_67.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MarkedBlowupSequenceBoundary
import Definitions.hex_e3.hex_71.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_SupportStrictTransformUnion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.WeightsCompactStabilizer
open FunctorialResolution
theorem solution {X X₁ : Scheme.{0}} (π : X₁ ⟶ X) (Z D : X.IdealSheafData) :
    strictTransform π Z D = Blowup.strictTransform π Z D := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
