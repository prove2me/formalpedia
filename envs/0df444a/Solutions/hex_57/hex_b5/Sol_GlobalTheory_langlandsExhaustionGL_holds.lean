-- Prove2me | solution 1 for GlobalTheory.langlandsExhaustionGL_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T09:46:59.802482+00:00
-- url     : https://prove2.me/submissions/c2d08534-0dea-4d67-bd41-0b5dfd6456c4

import Mathlib
import Definitions.hex_01.hex_09.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_LanglandsMultisegmentsOfSeg
import Definitions.hex_d6.hex_54.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_GrothendieckRingPolynomialOfSeg
import Definitions.hex_d7.hex_93.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_SegmentSubquotients_SegmentRepresentation
import Definitions.hex_cd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LanglandsExhaustionGLHolds
import Theorems.hex_9a.hex_d5.Thm_CompanionTheory_Exh_langlandsExhaustionGL_of_seg
import Theorems.hex_4d.hex_f2.Thm_CompanionTheory_RgGu_segmentRepresentation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.LanglandsExhaustionGL :=
  CompanionTheory.Exh.langlandsExhaustionGL_of_seg CompanionTheory.RgGu.segmentRepresentation
end GlobalTheory
