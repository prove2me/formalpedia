-- Prove2me | solution 1 for CrystallineSemistableComparison.D.des_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:36:08.45049+00:00
-- url     : https://prove2.me/submissions/1e46a28a-13c7-4599-ba20-ec5f484d9555

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_30.hex_d0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesUnOne
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Definitions.hex_6e.hex_08.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SemilinearOfAdditive
import Definitions.hex_5d.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_UDAuxFil
import Definitions.hex_f6.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesAcrZero
import Theorems.hex_40.hex_2a.Thm_CrystallineSemistableComparison_D_des_span
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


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
theorem _root_.solution {R : Type} [CommRing R] (F : PAlg l ⥤ ModuleCat.{0} R) (σ : Ainf l →+* R) (n : ℕ)
    (hk : ∀ (A : PAlg l) (x : F.obj A), σ ((l : Ainf l) ^ n) • x = 0) (hr : ∀ k, Des F (σ (rtW l k)))
    (s : Ainf l) (hs : s ∈ Ideal.span (insert ((l : Ainf l) ^ n) (Set.range (rtW l)))) : Des F (σ s) := by
  have hm := Ideal.mem_map_of_mem σ hs
  rw [Ideal.map_span] at hm
  refine des_span (testι l) F _ ?_ _ hm
  rintro _ ⟨b, hb, rfl⟩
  rcases hb with rfl | ⟨k, rfl⟩
  · exact Or.inr hk
  · exact Or.inl (hr k)
end CrystallineSemistableComparison.D
