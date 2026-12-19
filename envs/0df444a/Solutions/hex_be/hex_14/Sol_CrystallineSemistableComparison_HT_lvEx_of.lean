-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.lvEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:48:47.911276+00:00
-- url     : https://prove2.me/submissions/1cdc2ae0-8c13-44c2-81db-9d623d067ecf

import Mathlib
import Definitions.hex_71.hex_f5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ToYIsFirstChernIff
import Definitions.hex_2f.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_GaloisTTransform
import Definitions.hex_a4.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmoothQ
import Definitions.hex_c7.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_RedInEx
import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_60.hex_69.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CrisSurj
import Theorems.hex_54.hex_09.Thm_CrystallineSemistableComparison_HT_br
import Theorems.hex_3f.hex_35.Thm_CrystallineSemistableComparison_HT_red_ex
import Theorems.hex_3b.hex_80.Thm_CrystallineSemistableComparison_HT_Br_sys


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
theorem _root_.solution (h : ∃ S : LevSys (per l K), S.Good ∧ ∀ m, (S.L m).CrisOK) : LvEx l K := fun ht hs =>
  h.elim fun S hS => (br l K ht hs).sys S hS.1 fun m n => red_ex l K (S.L m) (hS.1.lev m) (hS.2 m) n
end CrystallineSemistableComparison.HT
