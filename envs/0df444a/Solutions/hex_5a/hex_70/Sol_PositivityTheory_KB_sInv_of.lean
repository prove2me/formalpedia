-- Prove2me | solution 1 for PositivityTheory.KB.sInv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:46:17.227264+00:00
-- url     : https://prove2.me/submissions/81568673-7998-4716-b87a-999339b4a033

import Definitions.hex_15.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SwtAll
import Definitions.hex_84.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SInvOf
import Theorems.hex_e8.hex_f0.Thm_PositivityTheory_KB_BlockInvariants_aGood
import Theorems.hex_78.hex_40.Thm_PositivityTheory_KB_BlockInvariants_sinv_of_swt
import Theorems.hex_e3.hex_b2.Thm_PositivityTheory_KB_BlockInvariants_swt_all
import Theorems.hex_84.hex_73.Thm_PositivityTheory_KB_TwAG_aGood


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KB
namespace PositivityTheory.KB
theorem _root_.solution : SChain → SEv → SPsi → SStokes → SInv := fun hC hE hP hS =>
  BlockInvariants.sinv_of_swt hC hP hS BlockInvariants.aGood (BlockInvariants.swt_all hE hS)
end PositivityTheory.KB
