-- Prove2me | solution 1 for CrystallineSemistableComparison.bcr_le_bst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:58:53.956597+00:00
-- url     : https://prove2.me/submissions/e29f62fa-a2d2-49f7-b35a-c1b93841de32

import Mathlib
import Definitions.hex_a8.hex_0c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BcrisRegularPeriodRing
import Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
import Definitions.hex_e2.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_HodgeTateFromSandwich
import Definitions.hex_7a.hex_52.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Development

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
namespace CrystallineSemistableComparison
theorem _root_.solution (l : ℕ) [Fact l.Prime] : Bcr l ≤ Bst l :=
  Subring.closure_mono (Set.union_subset_union_right _ (by
    intro x hx
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)))
end CrystallineSemistableComparison
