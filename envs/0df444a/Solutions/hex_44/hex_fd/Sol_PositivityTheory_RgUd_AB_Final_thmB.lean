-- Prove2me | solution 1 for PositivityTheory.RgUd.AB.Final.thmB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:56:21.703972+00:00
-- url     : https://prove2.me/submissions/5b00ca83-fa96-4213-a216-b84837e0440c

import Definitions.hex_7a.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_FormTraceDistrGL
import Definitions.hex_5e.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_DetPfTrGL
import Definitions.hex_d4.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_MemSBIffSupportedIn
import Definitions.hex_7c.hex_12.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_DetUpdateRowOneLast
import Definitions.hex_04.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_EventuallyConjGL
import Definitions.hex_0c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_IsLocallyConstantIndicatorOne
import Definitions.hex_30.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_FiniteImageOfEventually
import Definitions.hex_65.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_ThmA
import Theorems.hex_d9.hex_06.Thm_PositivityTheory_RgUd_AB_Pf_thmB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.AB PositivityTheory.RgUd.AB.Final
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.AB.Final
theorem _root_.solution : ThmA k → ThmB k := Pf.thmB k
end PositivityTheory.RgUd.AB.Final
