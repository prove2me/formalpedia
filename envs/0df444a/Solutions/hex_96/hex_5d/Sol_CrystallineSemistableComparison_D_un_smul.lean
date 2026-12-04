-- Prove2me | solution 1 for CrystallineSemistableComparison.D.un_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:08:01.697333+00:00
-- url     : https://prove2.me/submissions/9b17be5d-ba0e-4217-a8e2-301a80c3fd5c

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded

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
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
open CrystallineSemistableComparison CrystallineSemistableComparison.D
open PAlg
variable {l : ℕ} [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (A : PAlg l) (n : ℕ) (a : Ainf l) (x : A.W) :
    (a • (show (UnF l n).obj A from Ideal.Quotient.mk _ (A.th x))) =
      (show (UnF l n).obj A from Ideal.Quotient.mk _ (A.th (A.sW a * x))) := rfl
end CrystallineSemistableComparison.D
