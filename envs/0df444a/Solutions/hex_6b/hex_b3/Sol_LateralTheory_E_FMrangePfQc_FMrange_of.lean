-- Prove2me | solution 1 for LateralTheory.E.FMrangePfQc.FMrange_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:50:32.065588+00:00
-- url     : https://prove2.me/submissions/6af9c112-601c-47a1-8563-65cd16ebe570

import Definitions.hex_d3.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePf
import Definitions.hex_30.hex_2d.Def_Development_EtaleCohomology_EtaleSheaves_FMrangePfQc
import Theorems.hex_6a.hex_80.Thm_LateralTheory_E_FMrangePfQc_QcIdem_pf
import Theorems.hex_ae.hex_1f.Thm_LateralTheory_E_FMrangePf_FMrange_of_leaves


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut LateralTheory.E.SysFMPf LateralTheory.E.FMrangePf
open LateralTheory LateralTheory.E LateralTheory.E.FMrangePfQc
namespace LateralTheory.E.FMrangePfQc
theorem _root_.solution (hI : IdemLift) : FMrange :=
  FMrange_of_leaves hI QcIdem_pf
end LateralTheory.E.FMrangePfQc
