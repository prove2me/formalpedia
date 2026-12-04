-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.bij_trunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:46:09.208812+00:00
-- url     : https://prove2.me/submissions/642935e1-a74a-45c9-906a-4f93780caa5a

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Theorems.hex_de.hex_1d.Thm_CrystallineSemistableComparison_Onto_bij_resU_of_sq
import Theorems.hex_f3.hex_f6.Thm_CrystallineSemistableComparison_Pb_refl
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull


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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {K : Type} [CommRing K] {Z : Scheme.{0}}
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution (q : Z ⟶ Spec (CommRingCat.of K)) (a n : ℕ) (𝒱 : Set Z.Opens) :
    Function.Bijective ((resU (G q a) (stT_le_stA q (a + 1) 𝒱)).pull n) :=
  bij_resU_of_sq q _ a n (Pb.refl ⊤ 1 (a + 1) (Or.inl ⟨rfl, rfl⟩) 𝒱 (stT_le_stA q (a + 1) 𝒱) (a : ℤ) ((a : ℤ) + 1)
    (by push_cast; exact le_rfl) n)
end CrystallineSemistableComparison.Onto
