-- Prove2me | solution 1 for GlobalTheory.T.cohomological_csd_tempered_of_segments
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:30:59.592244+00:00
-- url     : https://prove2.me/submissions/62ab6841-570c-405f-a0d1-ed4cb245e2d8

import Mathlib
import Definitions.hex_fc.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CohomologicalCsdTemperedOfSegments
import Definitions.hex_49.hex_97.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiTempered_ce47a9e481d5e65e
import Definitions.hex_65.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TemperedProductOfSquareIntegrable_18c0854f52a74ae8
import Definitions.hex_0f.hex_43.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__EssSquareIntegrableSegments_494181717effd488
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_b8.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CohomologicalCsdTemperedOfSegmentsStatement
import Theorems.hex_22.hex_38.Thm_GlobalTheory_Published_cohomologicalCsdTempered_of_caraianiTempered


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.CaraianiTempered → GlobalTheory.Published.TemperedProductOfSquareIntegrable → GlobalTheory.Published.EssSquareIntegrableSegments → GlobalTheory.Published.CohomologicalCsdTempered := by
  first | exact @GlobalTheory.Published.cohomologicalCsdTempered_of_caraianiTempered | exact GlobalTheory.Published.cohomologicalCsdTempered_of_caraianiTempered | (intros; apply GlobalTheory.Published.cohomologicalCsdTempered_of_caraianiTempered <;> assumption)
end _root_.GlobalTheory.T
