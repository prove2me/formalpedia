-- Prove2me | solution 1 for LateralTheory.KummerTheory.LHCut.locCok_of_cokAff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:36:28.248419+00:00
-- url     : https://prove2.me/submissions/a5bc0c4e-9522-4cd6-8f2c-dcf105293ba8

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_72.hex_8d.Def_Development_EtaleCohomology_KummerTheory_LocCokPf
import Theorems.hex_0e.hex_2c.Thm_LateralTheory_KummerTheory_LHCut_affNbhd
import Theorems.hex_47.hex_e1.Thm_LateralTheory_KummerTheory_LHCut_locCok_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut
namespace LateralTheory.KummerTheory.LHCut
theorem _root_.solution (hC : CokAff) : LocCok := locCok_of affNbhd hC
end LateralTheory.KummerTheory.LHCut
