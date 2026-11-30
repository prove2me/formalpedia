-- Prove2me | solution 1 for LateralTheory.DivDb.OpenCoset_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:51:33.447745+00:00
-- url     : https://prove2.me/submissions/a95966a4-5e96-4298-958f-0223f816e853

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_7b.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CosetOfCover
import Definitions.hex_70.hex_dd.Def_Development_EtaleCohomology_DivisorCycles_OpenCosetPf
import Theorems.hex_06.hex_eb.Thm_LateralTheory_DivDb_OpenCosetPf_main
import Theorems.hex_58.hex_c9.Thm_UpperTheory_Reformulated_B_Qn18_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb
namespace LateralTheory.DivDb
theorem _root_.solution (hChain : Chain) : OpenCoset := OpenCosetPf.main hChain
end LateralTheory.DivDb
