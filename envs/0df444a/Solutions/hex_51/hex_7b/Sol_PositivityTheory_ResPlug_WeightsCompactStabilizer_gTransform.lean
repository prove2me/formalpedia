-- Prove2me | solution 1 for PositivityTheory.ResPlug.WeightsCompactStabilizer.gTransform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:40:50.339507+00:00
-- url     : https://prove2.me/submissions/6eff7016-8567-48ef-9ec4-3a1de48366af

import Mathlib
import Definitions.hex_1d.hex_3b.Def_Development_ResolutionOfSingularities_Statements
import Definitions.hex_f3.hex_3f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_TransformedBoundaryComponents
import Definitions.hex_67.hex_b7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MarkedBlowupSequenceBoundary
import Definitions.hex_e3.hex_71.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_SupportStrictTransformUnion
import Theorems.hex_25.hex_3c.Thm_PositivityTheory_ResPlug_WeightsCompactStabilizer_support_strictTransform_union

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
namespace PositivityTheory.ResPlug.WeightsCompactStabilizer
theorem _root_.solution : GTransform := fun _ _ π Z D _ _ _ => support_strictTransform_union π Z D
end PositivityTheory.ResPlug.WeightsCompactStabilizer
