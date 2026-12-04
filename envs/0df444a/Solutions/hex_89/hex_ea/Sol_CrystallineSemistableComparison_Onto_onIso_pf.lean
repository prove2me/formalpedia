-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.onIso_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:20:36.36238+00:00
-- url     : https://prove2.me/submissions/1c9b5d31-d551-41d8-96be-b45ce020e48e

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_e3.hex_dc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_Faithful
import Theorems.hex_96.hex_16.Thm_CrystallineSemistableComparison_Onto_EquivalenceOnIso_essSurj
import Theorems.hex_7e.hex_2a.Thm_CrystallineSemistableComparison_Onto_EquivalenceOnIso_full
import Theorems.hex_d1.hex_25.Thm_CrystallineSemistableComparison_Onto_EquivalenceOnIso_faithful
import Theorems.hex_fe.hex_12.Thm_CrystallineSemistableComparison_Onto_EquivalenceOnIso_tau_bij
import Theorems.hex_8b.hex_bc.Thm_CrystallineSemistableComparison_P_adj_mor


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open EquivalenceOnIso
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution : OnIso := by
  intro K _ W Z q i _ U U' h hU a n
  have := faithful h a
  have := full h a
  have := essSurj U U' h hU a
  have : (morV i rfl a h).G.IsEquivalence := {}
  exact CrystallineSemistableComparison.P.adj_mor (morV i rfl a h) (tau_bij h a) n
end CrystallineSemistableComparison.Onto
