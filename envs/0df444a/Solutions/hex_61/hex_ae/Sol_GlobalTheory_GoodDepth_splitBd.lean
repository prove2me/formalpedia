-- Prove2me | solution 1 for GlobalTheory.GoodDepth.splitBd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:20:18.293051+00:00
-- url     : https://prove2.me/submissions/983cf0fb-fde3-422b-9066-0e2368ac1691

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_e5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitPrimeDepthContentBoundProof
import Theorems.hex_88.hex_85.Thm_GlobalTheory_SplitPackageBound_splitBd_of_supplies
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_CharBlock_chSupply
import Theorems.hex_5a.hex_90.Thm_GlobalTheory_T_monomialBlock_supply_both_typings


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds GlobalTheory.GoodDepth
open scoped BigOperators
namespace GlobalTheory.GoodDepth
theorem _root_.solution : SplitBd :=
  GlobalTheory.SplitPackageBound.splitBd_of_supplies GlobalTheory.CharBlock.chSupply.2 GlobalTheory.T.monomialBlock_supply_both_typings.2
end GlobalTheory.GoodDepth
