-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.galBase_cris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:27:31.49734+00:00
-- url     : https://prove2.me/submissions/b5cc8994-4113-4c21-8dbf-902185423b8c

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
variable {A} {B : PAlg l}
variable (A)
namespace CrystallineSemistableComparison.PAlg
theorem _root_.solution (σ : Gal(PadicAlgCl l/K)) (n : ℕ) (a : Acris l) :
    galBase σ n ((base l).cris n a) = (base l).cris n (ACris.galCris σ a) := by
  rw [galBase, RingHom.comp_apply, mapAcr_cris, twAcr_cris]
end CrystallineSemistableComparison.PAlg
