-- Prove2me | solution 1 for LateralTheory.E.LCMapPf.LCMap_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:10:42.249119+00:00
-- url     : https://prove2.me/submissions/c70c7ee3-d7ba-46e8-9db8-924320e12fe8

import Definitions.hex_83.hex_53.Def_Development_EtaleCohomology_EtaleSheaves_LocallyConstantH0
import Definitions.hex_15.hex_24.Def_Development_EtaleCohomology_EtaleSheaves_LCMapPf
import Theorems.hex_18.hex_ab.Thm_LateralTheory_E_LCMapPf_twNat
import Theorems.hex_11.hex_e0.Thm_LateralTheory_E_LCMapPf_LCMap_of_parts
import Theorems.hex_fa.hex_26.Thm_LateralTheory_E_LCMapPf_lcSep
import Theorems.hex_93.hex_2f.Thm_LateralTheory_E_LCMapPf_lcGlue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LCMapPf
namespace LateralTheory.E.LCMapPf
theorem _root_.solution : LCMap := LCMap_of_parts twNat lcSep lcGlue
end LateralTheory.E.LCMapPf
