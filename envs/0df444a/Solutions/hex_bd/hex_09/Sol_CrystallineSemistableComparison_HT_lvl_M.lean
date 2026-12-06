-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.lvl_M
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:04:42.974003+00:00
-- url     : https://prove2.me/submissions/d52299dd-a5da-4a10-905a-070d1d8e309a

import Mathlib
import Definitions.hex_a9.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CmpPutrNe
import Definitions.hex_8c.hex_07.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ReductionCommutesTMor
import Definitions.hex_0b.hex_a5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EpsTA
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_b6.hex_d2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_SubsingletonH
import Definitions.hex_8f.hex_7e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_InWmTeichmullerSubOne
import Definitions.hex_3e.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_AtlasOf
import Definitions.hex_e5.hex_cd.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ExistsIsLiftOfEtP
import Theorems.hex_ff.hex_18.Thm_CrystallineSemistableComparison_HT_Ex_lvl_all
import Theorems.hex_db.hex_4a.Thm_P2M_CrystallineSemistableComparison_GlueB__atlas_of_6fb9db24c9c2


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
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris Formalism.Per6
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH PAlg B
variable {l : ℕ} [Fact l.Prime]
variable {K : IntermediateField ℚ_[l] (PadicAlgCl l)} (ht : TFil l) {e : E.EtFam l K}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution {M : Model l K} (hM : M.Sm) (j : ℕ) : ∃ N, ∀ n, Ex.Lvl (schFn M.p) (okToOC l K) ht N j n :=
  (GlueB'.atlas_of hM).elim fun _ hA => Ex.lvl_all _ _ ht hA.some j
end CrystallineSemistableComparison.HT
