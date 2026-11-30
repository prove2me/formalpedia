-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.INST.swapped_highest_weight_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:23:46.183947+00:00
-- url     : https://prove2.me/submissions/de6bdf9e-86e1-4ccd-85e4-39e9309d9931

import Definitions.hex_05.hex_55.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SpreadSquare
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_5d.hex_eb.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LHwrowLemmas
import Definitions.hex_c9.hex_95.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_SwappedHighestWeightNeZero
import Theorems.hex_ba.hex_1e.Thm_Formalism_InvariantFactorPaths_INST_swap_mem_swappedDualWeyl
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.INST
open Formalism.GradedWeylDivisibility Formalism.GM.M Formalism.GM.DimensionMonotonicity Formalism.InvariantFactorPaths.PW
variable {p : ℕ} [Fact p.Prime] {r n : ℕ}
namespace Formalism.InvariantFactorPaths.INST
theorem _root_.solution (hn : n ≤ r) (ν : Fin n → ℕ) (hν : Antitone ν) : swappedHighestWeight p hn ν ∈ swappedDualWeyl p r n ν :=
  swap_mem_swappedDualWeyl (hwMem ℚ_[p] r n hn ν hν)
end Formalism.InvariantFactorPaths.INST
