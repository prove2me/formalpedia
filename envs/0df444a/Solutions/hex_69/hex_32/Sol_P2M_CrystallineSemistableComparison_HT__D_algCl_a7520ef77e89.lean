-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_HT__D_algCl_a7520ef77e89
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:39:24.940554+00:00
-- url     : https://prove2.me/submissions/0b6af168-ca03-4e5c-99e0-84042a544f1b

import Mathlib
import Definitions.hex_71.hex_f5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ToYIsFirstChernIff
import Definitions.hex_2f.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_GaloisTTransform
import Definitions.hex_a4.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmoothQ
import Definitions.hex_c7.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_RedInEx
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_60.hex_69.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CrisSurj
import Theorems.hex_fd.hex_ca.Thm_GroundTheory_PAdicHodge_thetaAlgHom_algClToBdR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GroundTheory.PAdicHodge Formalism.Per6 DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb Pb.Kap PAlg
variable (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l))
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (x : PadicAlgCl l) : θD l (algClToBdR l x) = clToC l x := thetaAlgHom_algClToBdR l x
end CrystallineSemistableComparison.HT
