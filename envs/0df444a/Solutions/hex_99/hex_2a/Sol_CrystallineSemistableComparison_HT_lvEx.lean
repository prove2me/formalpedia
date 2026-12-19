-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.lvEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:54:01.593543+00:00
-- url     : https://prove2.me/submissions/973f0d58-740e-4ffc-83f3-bcb5b6012839

import Mathlib
import Definitions.hex_60.hex_69.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CrisSurj
import Definitions.hex_29.hex_9d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_LatLink
import Definitions.hex_60.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_LvLink
import Theorems.hex_89.hex_0b.Thm_CrystallineSemistableComparison_HT_levSys_ex
import Theorems.hex_be.hex_14.Thm_CrystallineSemistableComparison_HT_lvEx_of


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
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K] : LvEx l K :=
  lvEx_of l K levSys_ex
end CrystallineSemistableComparison.HT
