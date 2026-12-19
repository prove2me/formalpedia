-- Prove2me | solution 1 for PositivityTheory.Exh.langlandsMultisegments_of_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T09:45:01.104983+00:00
-- url     : https://prove2.me/submissions/71063f7d-adf1-40cc-ac40-12171a912163

import Definitions.hex_3f.hex_e1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_ExhaustionOfThree
import Definitions.hex_ad.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_EmbeddingMiddleFactorTriple
import Definitions.hex_9d.hex_e9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_LUnlinkedIrrOfSeg
import Definitions.hex_7c.hex_f8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_LanglandsMultisegmentsOfSeg
import Theorems.hex_60.hex_78.Thm_PositivityTheory_Exh_langlandsExhaustionGL_of_seg
import Theorems.hex_83.hex_43.Thm_PositivityTheory_Exh_lUnlinkedIrr_of_seg
import Theorems.hex_26.hex_d9.Thm_PositivityTheory_Exh_multisegments_of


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
theorem _root_.solution (hZ : GlobalTheory.Published.SegmentRepresentation) : GlobalTheory.Published.LanglandsMultisegments :=
  multisegments_of hZ (lUnlinkedIrr_of_seg hZ) (langlandsExhaustionGL_of_seg hZ)
end PositivityTheory.Exh
