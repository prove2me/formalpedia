-- Prove2me | solution 1 for PositivityTheory.JsR.localExpBound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T08:49:33.672147+00:00
-- url     : https://prove2.me/submissions/396b85fa-da3e-4acc-90e7-a69800f60f90

import Definitions.hex_7e.hex_32.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_RamifiedExponentBounds_LocalSpreadOfLocalExpBound
import Definitions.hex_17.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_ExpBound
import Definitions.hex_bf.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_GenericUnitary_IsGenericOfEquiv
import Definitions.hex_55.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnitaryDualGLOfTwo
import Definitions.hex_b6.hex_79.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_RamifiedExponentBounds_LocalExpBoundHolds
import Theorems.hex_3c.hex_57.Thm_GlobalTheory_RgGu_Holds_genericUnlinkedGL_holds
import Theorems.hex_5c.hex_32.Thm_PositivityTheory_RgUd_Exp_Final_expBound
import Theorems.hex_98.hex_bc.Thm_PositivityTheory_RgUd_Exp_genUnitCCOf
import Theorems.hex_12.hex_79.Thm_PositivityTheory_RgUd_UOrder_log_norm_centralChar_u
import Theorems.hex_b1.hex_fa.Thm_PositivityTheory_RgUd_expBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.JsR
namespace PositivityTheory.JsR
theorem _root_.solution : LocalExpBound := by
  intro k _ _ _ _ _ N V _ _ π hs hi hu hg
  obtain ⟨h, δ, Δ, s, hΔ, hc, hb, hd⟩ := PositivityTheory.RgUd.Exp.genUnitCCOf PositivityTheory.RgUd.expBound GlobalTheory.RgGu.Holds.genericUnlinkedGL_holds
    k N V π hs hi hu hg
  exact ⟨h, δ, Δ, s, hΔ, fun j _ hω z => PositivityTheory.RgUd.UOrder.log_norm_centralChar_u (hΔ j) (hc j) hω z, hb, hd⟩
end PositivityTheory.JsR
