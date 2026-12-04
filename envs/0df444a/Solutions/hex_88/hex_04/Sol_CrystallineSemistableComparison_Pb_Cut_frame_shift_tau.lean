-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Cut.frame_shift_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:37:27.5609+00:00
-- url     : https://prove2.me/submissions/5ef3929a-bffb-4937-aabc-cd8d3b503a08

import Mathlib
import Definitions.hex_b2.hex_ac.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_TruncationHomExt
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Theorems.hex_4d.hex_34.Thm_CrystallineSemistableComparison_Auxfc_E1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {d : ℕ}
open CrystallineSemistableComparison.Pb.Cut
variable (E : Frame Φ (d + 1))
namespace CrystallineSemistableComparison.Pb.Cut
theorem _root_.solution (i : Fin d) {Y : Cut E} (σ σ' : (E1 E).D ⟶ Y) : (E1 E).τ i σ σ' = E.τ i.succ σ.1 σ'.1 := rfl
end CrystallineSemistableComparison.Pb.Cut
