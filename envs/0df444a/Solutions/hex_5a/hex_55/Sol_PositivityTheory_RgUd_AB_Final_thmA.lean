-- Prove2me | solution 1 for PositivityTheory.RgUd.AB.Final.thmA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:52:44.830358+00:00
-- url     : https://prove2.me/submissions/c29b7c82-5862-423a-bffa-a68f6e2993b4

import Definitions.hex_7a.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_FormTraceDistrGL
import Definitions.hex_5e.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_DetPfTrGL
import Definitions.hex_d4.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_MemSBIffSupportedIn
import Definitions.hex_7c.hex_12.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_DetUpdateRowOneLast
import Definitions.hex_04.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_EventuallyConjGL
import Definitions.hex_0c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_IsLocallyConstantIndicatorOne
import Definitions.hex_30.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_FiniteImageOfEventually
import Definitions.hex_65.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_ThmA
import Theorems.hex_61.hex_7c.Thm_PositivityTheory_RgUd_AB_Pf_coreX
import Theorems.hex_ae.hex_e2.Thm_PositivityTheory_RgUd_AB_Pf_ltEquiv
import Theorems.hex_90.hex_09.Thm_PositivityTheory_RgUd_AB_Pf_pfAct
import Theorems.hex_bf.hex_21.Thm_PositivityTheory_RgUd_AB_Pf_phiEquiv
import Theorems.hex_6b.hex_89.Thm_PositivityTheory_RgUd_AB_Pf_phiIndep
import Theorems.hex_b3.hex_3a.Thm_PositivityTheory_RgUd_AB_Pf_phiInt
import Theorems.hex_e0.hex_c7.Thm_PositivityTheory_RgUd_AB_Pf_phiLin
import Theorems.hex_c1.hex_fb.Thm_PositivityTheory_RgUd_AB_Pf_phiNear
import Theorems.hex_a8.hex_bd.Thm_PositivityTheory_RgUd_AB_Pf_recover
import Theorems.hex_bb.hex_e2.Thm_PositivityTheory_RgUd_AB_Pf_thmA_of_core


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
theorem _root_.solution : ThmT k → ThmA k :=
  Pf.thmA_of_core k (Pf.coreX k (Pf.recover k (Pf.phiIndep (k := k)) (Pf.phiLin (k := k)) (Pf.phiInt (k := k)) (Pf.phiNear (k := k)) (Pf.pfAct (k := k))
    (Pf.ltEquiv (k := k) (Pf.phiEquiv (k := k)))))
end PositivityTheory.RgUd.AB.Final
