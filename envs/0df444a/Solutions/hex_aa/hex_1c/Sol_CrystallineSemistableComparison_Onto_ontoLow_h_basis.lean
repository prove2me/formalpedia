-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.ontoLow_h_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:47.389157+00:00
-- url     : https://prove2.me/submissions/b072a46a-23ed-4d93-9dc1-f40879e24b2e

import Definitions.hex_a4.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeTateFromSandwich
import Definitions.hex_e4.hex_37.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_OntoLow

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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution (P : HTPre l K) (N : Model l K) (a n : ℕ) (v : N.V n) {m : ℕ}
    (b : Module.Basis (Fin m) K (Hdg N.q a n)) (φ : Module.Dual K (Hdg N.q a n)) :
    P.h N a n v φ = ∑ t, kC K (φ (b t)) * P.h N a n v (b.coord t) := by
  conv_lhs => rw [← b.sum_dual_apply_smul_coord φ]
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => P.lin' N a n (φ (b t)) v (b.coord t)
end CrystallineSemistableComparison.Onto
