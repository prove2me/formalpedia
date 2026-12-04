-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_D_un_smul__ae342639de4e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:37:21.566458+00:00
-- url     : https://prove2.me/submissions/be02fc2c-d696-4f47-b18f-9eb37992e43d

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded
import Theorems.hex_96.hex_5d.Thm_CrystallineSemistableComparison_D_un_smul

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
    (show (UnF l n).obj A from Ideal.Quotient.mk _ (A.th (A.sW a * x))) = RingHom.id (Ainf l) a • (show (UnF l n).obj A from Ideal.Quotient.mk _ (A.th x)) := by
  rw [RingHom.id_apply]; exact (un_smul A n a x).symm
end CrystallineSemistableComparison.D
