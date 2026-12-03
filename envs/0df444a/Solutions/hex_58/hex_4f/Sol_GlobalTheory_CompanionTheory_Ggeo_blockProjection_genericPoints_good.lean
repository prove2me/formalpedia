-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ggeo.blockProjection_genericPoints_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T23:03:19.659695+00:00
-- url     : https://prove2.me/submissions/2870efce-5d5c-4c9e-ade4-d5c571c7cb89

import Mathlib
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_8e.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFourth
import Definitions.hex_44.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointsGoodStatement
import Theorems.hex_1c.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseCount_generic_points_good_for_intersection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo
namespace GlobalTheory.CompanionTheory.Ggeo
theorem _root_.solution : GroundTheory.Heights₂.Heights.Inter.GenericPointsAvoidBadLocus.Statement :=
  GlobalTheory.CompanionTheory.Ar.PB.BaseCount.generic_points_good_for_intersection
end GlobalTheory.CompanionTheory.Ggeo
