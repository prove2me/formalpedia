-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.fromBase_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:31:09.434683+00:00
-- url     : https://prove2.me/submissions/e73b06b6-4464-4ee0-8483-2f8a7677861d

import Mathlib
import Definitions.hex_c8.hex_b3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationSquareOfValuationMod
import Definitions.hex_80.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_FiltrationSpanDividedPowers
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration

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
namespace CrystallineSemistableComparison.PAlg
theorem _root_.solution {B : PAlg l} (f : A ⟶ B) : A.fromBase ≫ f = B.fromBase := Hom.ext (Hom.comm f)
end CrystallineSemistableComparison.PAlg
