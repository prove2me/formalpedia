-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss7.stLoss7W
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:51:07.846176+00:00
-- url     : https://prove2.me/submissions/658ae113-b414-4cd2-b502-057525dc9596

import Definitions.hex_b4.hex_75.Def_Formalism_LocalToGlobal_GlobalTheory_SmallShareWeightExists
import Definitions.hex_a3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesEight
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Definitions.hex_37.hex_12.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_DiscriminantSettingSatisfied
import Definitions.hex_fa.hex_7f.Def_Formalism_LocalToGlobal_GlobalTheory_LossRequirementsOfSmallShares
import Theorems.hex_9a.hex_d1.Thm_Formalism_MainNotions_Lnk_lossF_of_7W


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss7
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds Formalism.LFunctionChainParameters.SmallOrderPrimeLosses Formalism.L2.GlobalTheoryTheory.Loss
namespace Formalism.L2.GlobalTheoryTheory.Loss7
theorem _root_.solution : StLoss7W := fun _ Fm h1 h2 hW h3 => Lnk.lossF_of_7W Fm (losses_of_small_share_weight Fm h1 h2 h3) hW
end Formalism.L2.GlobalTheoryTheory.Loss7
