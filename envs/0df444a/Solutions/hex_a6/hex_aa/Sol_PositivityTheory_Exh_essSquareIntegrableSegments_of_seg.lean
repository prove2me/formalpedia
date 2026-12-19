-- Prove2me | solution 1 for PositivityTheory.Exh.essSquareIntegrableSegments_of_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T09:45:06.506913+00:00
-- url     : https://prove2.me/submissions/d94db40e-08e1-44ae-ac1c-7ce19f4dcb6b

import Definitions.hex_7c.hex_f8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_LanglandsMultisegmentsOfSeg
import Definitions.hex_c0.hex_0f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_ProbeL
import Mathlib
import Definitions.hex_6e.hex_00.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_EssSquareIntegrableSegmentsMain2
import Definitions.hex_6c.hex_4b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_SegmentJacquetAllStatement
import Definitions.hex_0b.hex_71.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopStd
import Definitions.hex_7f.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_EssSquareIntegrableSegmentsOfSeg
import Theorems.hex_0e.hex_17.Thm_GlobalTheory_CompanionTheory_LkSegCoarse_lSegJacquet
import Theorems.hex_c1.hex_02.Thm_GlobalTheory_CompanionTheory_SegCoarse_lSegJacquet
import Theorems.hex_1d.hex_60.Thm_PositivityTheory_Exh_lOrderFree_of
import Theorems.hex_32.hex_58.Thm_PositivityTheory_Exh_lSegExists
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
open PositivityTheory PositivityTheory.Exh
namespace PositivityTheory.Exh
theorem _root_.solution (hZ : GlobalTheory.Published.SegmentRepresentation) : GlobalTheory.Published.EssSquareIntegrableSegments := by
  have hI : GlobalTheory.Published.IrreducibleAdmissibleGL := PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top
  have hU := PositivityTheory.Exh.lUnlinkedIrr_of_seg hZ
  exact PositivityTheory.PfEss.essSquareIntegrableSegments_main2
    (PositivityTheory.Exh.langlandsExhaustionGL_of_seg hZ)
    PositivityTheory.Tls2.BZGL.standardFunctorsFiniteLength_top
    (fun k _ _ _ _ _ => PositivityTheory.Exh.lOrderFree_of hU k)
    (fun k _ _ _ _ _ => PositivityTheory.Exh.lSegExists k)
    (fun k _ _ _ _ _ => GlobalTheory.CompanionTheory.SegCoarse.lSegJacquet hI hZ)
end PositivityTheory.Exh
