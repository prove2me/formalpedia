-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.resU_bij_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:35:46.326273+00:00
-- url     : https://prove2.me/submissions/e3e73963-7153-42aa-95e2-67c7eed243ce

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs
import Theorems.hex_4e.hex_51.Thm_CrystallineSemistableComparison_Onto_resU_pull_self
import Theorems.hex_0e.hex_34.Thm_CrystallineSemistableComparison_Onto_resU_pull_trans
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
universe w u v
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution {P P' : ObjectProperty C} (h : P' ≤ P) (h' : P ≤ P') (n : ℕ) :
    Function.Bijective ((resU F h).pull n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨(resU F h').pull n, fun x => ?_, fun x => ?_⟩
  · rw [← resU_pull_trans F h h' le_rfl, resU_pull_self]
  · rw [← resU_pull_trans F h' h le_rfl, resU_pull_self]
end CrystallineSemistableComparison.Onto
