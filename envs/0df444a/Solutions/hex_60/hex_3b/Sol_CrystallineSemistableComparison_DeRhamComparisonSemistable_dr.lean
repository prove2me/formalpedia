-- Prove2me | solution 1 for CrystallineSemistableComparison.DeRhamComparisonSemistable.dr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:45:52.856251+00:00
-- url     : https://prove2.me/submissions/6e904e41-9058-40c2-9565-30392b1d52e8

import Mathlib
import Definitions.hex_7e.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_SemistableModelSemistable
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_e2.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_HodgeTateFromSandwich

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
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst GlobalTheory.LogCris
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison
namespace DeRhamComparisonSemistable
theorem _root_.solution (h : DeRhamComparisonSemistable) : FilteredDeRhamComparison := fun l _ K _ =>
  (h l K).elim fun C => ⟨⟨C.c, C.lin, C.lin', C.fin, C.equi, C.inj, C.fil, fun M hM _ => C.strict M hM, C.nat⟩⟩
end DeRhamComparisonSemistable
end CrystallineSemistableComparison
