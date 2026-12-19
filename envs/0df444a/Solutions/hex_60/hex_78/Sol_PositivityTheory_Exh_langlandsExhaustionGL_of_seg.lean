-- Prove2me | solution 1 for PositivityTheory.Exh.langlandsExhaustionGL_of_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T09:43:13.22547+00:00
-- url     : https://prove2.me/submissions/ee8bc207-c4d1-4c38-97e7-a9d7a5962e92

import Definitions.hex_3f.hex_e1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_ExhaustionOfThree
import Definitions.hex_ad.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_EmbeddingMiddleFactorTriple
import Definitions.hex_9d.hex_e9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_LUnlinkedIrrOfSeg
import Definitions.hex_7c.hex_f8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_LanglandsMultisegmentsOfSeg
import Theorems.hex_20.hex_9e.Thm_GlobalTheory_CompanionTheory_BZSegComm_lUnlinkedComm
import Theorems.hex_df.hex_96.Thm_P2M_PositivityTheory_Exh_midP__6e446ce4a234
import Theorems.hex_ad.hex_57.Thm_P2M_PositivityTheory_Exh_refineP__0a86dd3f16d0
import Theorems.hex_28.hex_12.Thm_P2M_PositivityTheory_Exh_swapP__3c5ca62f8c32
import Theorems.hex_3d.hex_43.Thm_PositivityTheory_Exh_exhaustion_of_three
import Theorems.hex_ad.hex_52.Thm_PositivityTheory_Exh_irreducibleAdmissibleGL
import Theorems.hex_83.hex_43.Thm_PositivityTheory_Exh_lUnlinkedIrr_of_seg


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
theorem _root_.solution (hZ : GlobalTheory.Published.SegmentRepresentation) : GlobalTheory.Published.LanglandsExhaustionGL := by
  have hU := lUnlinkedIrr_of_seg hZ
  exact exhaustion_of_three hZ hU fun k _ _ _ _ =>
    ⟨midP' k irreducibleAdmissibleGL, refineP' k,
      swapP' k (GlobalTheory.CompanionTheory.BZSegComm.lUnlinkedComm k irreducibleAdmissibleGL (hU k))⟩
end PositivityTheory.Exh
