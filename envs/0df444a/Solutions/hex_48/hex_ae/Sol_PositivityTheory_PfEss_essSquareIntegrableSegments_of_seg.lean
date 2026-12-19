-- Prove2me | solution 1 for PositivityTheory.PfEss.essSquareIntegrableSegments_of_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T09:45:12.212214+00:00
-- url     : https://prove2.me/submissions/a3d1d644-f697-4701-a77c-8678e3f41ea0

import Mathlib
import Definitions.hex_6e.hex_00.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_EssSquareIntegrableSegmentsMain2
import Definitions.hex_6c.hex_4b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_SegmentJacquetAllStatement
import Definitions.hex_0b.hex_71.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopStd
import Definitions.hex_7c.hex_f8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_LanglandsMultisegmentsOfSeg
import Definitions.hex_c9.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSegmentRepresentationStatement
import Definitions.hex_45.hex_49.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_HeadSeg
import Theorems.hex_fe.hex_b1.Thm_GlobalTheory_TL_exists_segment_representation
import Theorems.hex_02.hex_5d.Thm_GlobalTheory_TL_segment_jacquet_all
import Theorems.hex_2e.hex_76.Thm_GlobalTheory_T_exists_segment_representation
import Theorems.hex_50.hex_b1.Thm_GlobalTheory_T_segment_jacquet_all
import Theorems.hex_1d.hex_60.Thm_PositivityTheory_Exh_lOrderFree_of
import Theorems.hex_83.hex_43.Thm_PositivityTheory_Exh_lUnlinkedIrr_of_seg
import Theorems.hex_60.hex_78.Thm_PositivityTheory_Exh_langlandsExhaustionGL_of_seg
import Theorems.hex_42.hex_f0.Thm_PositivityTheory_PfEss_essSquareIntegrableSegments_main2
import Theorems.hex_58.hex_db.Thm_PositivityTheory_Tls2_BZGL_irreducibleAdmissibleGL_top
import Theorems.hex_3c.hex_6a.Thm_PositivityTheory_Tls2_BZGL_standardFunctorsFiniteLength_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.PfEss
namespace PositivityTheory.PfEss
theorem _root_.solution (hZ : GlobalTheory.Published.SegmentRepresentation) : GlobalTheory.Published.EssSquareIntegrableSegments :=
  essSquareIntegrableSegments_main2 (PositivityTheory.Exh.langlandsExhaustionGL_of_seg hZ) PositivityTheory.Tls2.BZGL.standardFunctorsFiniteLength_top
    (fun k _ _ _ _ _ => PositivityTheory.Exh.lOrderFree_of (PositivityTheory.Exh.lUnlinkedIrr_of_seg hZ) k)
    (fun _ _ _ _ _ _ Δ => GlobalTheory.T.exists_segment_representation PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top Δ)
    fun _ _ _ _ _ _ => GlobalTheory.T.segment_jacquet_all PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top hZ
end PositivityTheory.PfEss
