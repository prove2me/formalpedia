-- Prove2me | solution 1 for CrystallineSemistableComparison.E.twUg_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:44:02.875158+00:00
-- url     : https://prove2.me/submissions/6aab6800-d806-4e4e-a2dc-13b436ccd399

import Mathlib
import Definitions.hex_ea.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_MapUgCToUg
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts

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
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.E
open CH GlobalTheory.EtC
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.E
theorem _root_.solution (σ : Gal(PadicAlgCl l/K)) (A : PAlg l) (x : (PAlg.tw σ A).U) :
    twUg σ A (algebraMap _ _ x) = algebraMap _ _ (PAlg.twU σ A x) := by
  unfold twUg
  rw [Localization.awayLift, IsLocalization.Away.lift_eq]
  rfl
end CrystallineSemistableComparison.E
