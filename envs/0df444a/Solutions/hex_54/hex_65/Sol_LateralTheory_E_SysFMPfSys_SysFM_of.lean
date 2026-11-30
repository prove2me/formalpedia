-- Prove2me | solution 1 for LateralTheory.E.SysFMPfSys.SysFM_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:36:55.986166+00:00
-- url     : https://prove2.me/submissions/ccae10fa-aa64-4e94-a6fb-da0badf3292c

import Definitions.hex_0e.hex_f1.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfAlg
import Definitions.hex_b2.hex_7f.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfSys
import Theorems.hex_a7.hex_dd.Thm_LateralTheory_E_SysFMPfSys_Sys_of
import Theorems.hex_6a.hex_fb.Thm_LateralTheory_E_SysFMPf_SysFM_of
import Theorems.hex_ce.hex_73.Thm_LateralTheory_E_SysPf_Sys_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut LateralTheory.E.SysFMPf LateralTheory.E.SysFMPfAlg
open LateralTheory LateralTheory.E LateralTheory.E.SysFMPfSys
namespace LateralTheory.E.SysFMPfSys
theorem _root_.solution (hI : IdemSec) (hE : FMex) (hR : FMrange) : LateralTheory.E.NbIsoPf.SysFM :=
  LateralTheory.E.SysFMPf.SysFM_of (Sys_of hI) hE hR
end LateralTheory.E.SysFMPfSys
