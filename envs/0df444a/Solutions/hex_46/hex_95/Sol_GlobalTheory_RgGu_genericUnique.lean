-- Prove2me | solution 1 for GlobalTheory.RgGu.genericUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T08:42:55.734082+00:00
-- url     : https://prove2.me/submissions/afe31139-cc04-4e86-ab15-018f3bd6310a

import Mathlib
import Definitions.hex_25.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_ExistsEquivOfMapUnivEq
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_96.hex_20.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerHeredity_Replay
import Definitions.hex_9b.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_WhitCuspOfSegCuspGeneric
import Definitions.hex_bc.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_CuspidalGenericity_Bridge
import Definitions.hex_84.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_TopAll
import Theorems.hex_aa.hex_a1.Thm_GlobalTheory_BZSeg_Cusp_cuspGeneric
import Theorems.hex_c5.hex_28.Thm_GlobalTheory_RgGu_genericUnique_of
import Theorems.hex_58.hex_db.Thm_PositivityTheory_Tls2_BZGL_irreducibleAdmissibleGL_top
import Theorems.hex_ed.hex_25.Thm_PositivityTheory_rg_gu_hered2_whitHeredity_all
import Theorems.hex_dc.hex_40.Thm_PositivityTheory_rg_gu_whit_whitRankIrr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RgGu
namespace GlobalTheory.RgGu
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    GenericUnique k :=
  genericUnique_of PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top (PositivityTheory.rg.gu.hered2.whitHeredity_all k)
    (PositivityTheory.rg.gu.whit.whitRankIrr k) (GlobalTheory.BZSeg.Cusp.cuspGeneric k)
end GlobalTheory.RgGu
