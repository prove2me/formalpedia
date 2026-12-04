-- Prove2me | solution 1 for CrystallineSemistableComparison.D.des_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:35:28.379646+00:00
-- url     : https://prove2.me/submissions/c82f209d-a9d9-46e0-9d82-ea9d79925ca6

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Definitions.hex_41.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_PowersGood
import Definitions.hex_21.hex_8d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesTens
import Theorems.hex_30.hex_03.Thm_CrystallineSemistableComparison_D_rt_ideal
import Theorems.hex_28.hex_0a.Thm_CrystallineSemistableComparison_D_des_ff
import Theorems.hex_cc.hex_04.Thm_CrystallineSemistableComparison_D_powers_good
import Theorems.hex_5e.hex_66.Thm_CrystallineSemistableComparison_D_toPf_full
import Theorems.hex_29.hex_1e.Thm_CrystallineSemistableComparison_P_induct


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
theorem _root_.solution (h : ObFacts l) (N : Type) [AddCommGroup N] [Module (Ob l) N] (M : ℕ) (hN : ∀ x : N, pFlat l ^ M • x = 0) (k : ℕ) :
    Des (toPf l ⋙ tensF l (Ob l) N) (rt l k) := by
  have := (toPf_full l).1
  have := (toPf_full l).2
  have hdes : DesJ (testι l ⋙ toPf l) (tensF l (Ob l) N) (rt l k) := fun A =>
    CrystallineSemistableComparison.P.induct (testι l ⋙ toPf l) (tensF l (Ob l) N) _ (rt_ideal l) (fun A => powers_good l h N M hN A) A _
      (Ideal.subset_span ⟨k, rfl⟩)
  exact des_ff (testι l) (toPf l) _ _ hdes
end CrystallineSemistableComparison.D
