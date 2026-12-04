-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Cut.criterion_truncation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:37:10.304104+00:00
-- url     : https://prove2.me/submissions/4886d055-b91b-4bb2-9866-c514f0eb320c

import Mathlib
import Definitions.hex_b2.hex_ac.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_TruncationHomExt
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation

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
theorem _root_.solution {a : ℤ → IdF Φ.A} {r : ℤ} (h : Q.Crit a r) : (Q1 Q).Crit (fun r => (a r).res (U E)) r :=
  fun Y b => h Y.T b
end CrystallineSemistableComparison.Pb.Cut
