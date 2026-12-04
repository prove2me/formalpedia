-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Cut.ladder_truncation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:43:43.995903+00:00
-- url     : https://prove2.me/submissions/4e3c0c2a-cac3-486c-ae53-a496d030fc70

import Mathlib
import Definitions.hex_b2.hex_ac.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_TruncationHomExt
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Theorems.hex_46.hex_a2.Thm_CrystallineSemistableComparison_Pb_Cut_criterion_truncation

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
variable {E} (Q : Poly Φ)
namespace CrystallineSemistableComparison.Pb.Cut
theorem _root_.solution {a b : ℤ → IdF Φ.A} {r : ℤ} (h : Q.Ladder a b r) :
    (Q1 Q).Ladder (fun r => (a r).res (U E)) (fun r => (b r).res (U E)) r :=
  ⟨fun r' Y => h.le r' Y.T, fun r' hr => criterion_truncation Q (h.ca r' hr), fun r' hr => criterion_truncation Q (h.cb r' hr)⟩
end CrystallineSemistableComparison.Pb.Cut
