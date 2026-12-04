-- Prove2me | solution 1 for CrystallineSemistableComparison.D.seq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:58:19.358323+00:00
-- url     : https://prove2.me/submissions/cf3eb6e4-7735-45e8-a859-beae537b45dc

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_30.hex_d0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesUnOne
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Definitions.hex_6e.hex_08.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SemilinearOfAdditive
import Definitions.hex_5d.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_UDAuxFil
import Definitions.hex_f6.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesAcrZero
import Theorems.hex_93.hex_e9.Thm_CrystallineSemistableComparison_D_mkAcr_surj
import Theorems.hex_55.hex_7d.Thm_CrystallineSemistableComparison_D_acr_smul_eq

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
universe w v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (n : ℕ) (A : PAlg l) (α : A.Acr 1 →+ A.Acr (n + 1))
    (hmk : ∀ y : A.Acr0, α (A.mkAcr 1 y) = A.mkAcr (n + 1) ((l : A.Acr0) ^ n * y)) (a : Ainf l) (x : A.Acr 1) :
    α (algebraMap (Ainf l) (Acris l) a • x) = algebraMap (Ainf l) (Acris l) a • α x := by
  obtain ⟨y, rfl⟩ := mkAcr_surj l A 1 x
  rw [acr_smul_eq, acr_smul_eq, ← map_mul, hmk, hmk, ← map_mul, mul_left_comm]
end CrystallineSemistableComparison.D
