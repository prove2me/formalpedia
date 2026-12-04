-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.dp_galBase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:17:50.00618+00:00
-- url     : https://prove2.me/submissions/912a2bb9-10ae-4c1a-883f-f7b05f1f43c4

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Theorems.hex_41.hex_39.Thm_CrystallineSemistableComparison_PAlg_dp_mapAcr
import Theorems.hex_21.hex_9b.Thm_CrystallineSemistableComparison_PAlg_dp_twAcr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (A : PAlg l)
variable {A} {B : PAlg l}
variable (A)
namespace CrystallineSemistableComparison.PAlg
theorem _root_.solution (σ : Gal(PadicAlgCl l/K)) (n : ℕ) :
    DividedPowers.IsDPMorphism ((base l).pdFil n) ((base l).pdFil n) (galBase σ n) :=
  DividedPowers.IsDPMorphism.comp _ (dp_twAcr _ σ n) (dp_mapAcr (baseTw σ) n)
end CrystallineSemistableComparison.PAlg
