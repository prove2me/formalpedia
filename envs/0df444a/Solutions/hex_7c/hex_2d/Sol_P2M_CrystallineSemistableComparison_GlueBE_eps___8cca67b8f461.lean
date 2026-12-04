-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_GlueBE_eps___8cca67b8f461
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:58:51.698668+00:00
-- url     : https://prove2.me/submissions/94f2a9ba-ae66-408b-abe6-89e712ee90cb

import Mathlib
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_32.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_MapUSharp
import Definitions.hex_c6.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaPeriod
import Definitions.hex_6c.hex_23.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ExistsEpsPeriodTUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge Formalism.Per6 DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison CrystallineSemistableComparison.GlueBE
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.GlueBE
theorem _root_.solution : (eps l).μ = algebraMap (AInf ℂ_[l] l) (ACris.ACris ℂ_[l] l) (AInf.mu (epsilon l)) := by
  rw [B.Eps.μ, B.Eps.qk, AInf.mu, map_sub, map_one]
  rfl
end CrystallineSemistableComparison.GlueBE
