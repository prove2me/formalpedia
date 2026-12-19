-- Prove2me | solution 1 for PositivityTheory.Exh.langlandsMultisegments_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T09:46:34.526375+00:00
-- url     : https://prove2.me/submissions/41cc3635-92ca-48a4-8471-cbbab1053599

import Definitions.hex_7f.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_EssSquareIntegrableSegmentsOfSeg
import Definitions.hex_8c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SegmentJacquetSubquotients_SegmentRepresentation
import Definitions.hex_4d.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_Outright
import Theorems.hex_5b.hex_cf.Thm_PositivityTheory_Exh_langlandsMultisegments_of_seg
import Theorems.hex_b5.hex_7d.Thm_PositivityTheory_RgGu_segmentRepresentation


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
theorem _root_.solution : GlobalTheory.Published.LanglandsMultisegments := langlandsMultisegments_of_seg PositivityTheory.RgGu.segmentRepresentation
end PositivityTheory.Exh
