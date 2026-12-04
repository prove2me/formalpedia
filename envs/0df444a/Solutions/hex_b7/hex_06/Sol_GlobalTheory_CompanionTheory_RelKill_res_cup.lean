-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RelKill.res_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:51:34.094091+00:00
-- url     : https://prove2.me/submissions/c94a67e6-2229-4eb6-acb9-bcbe1ff050a0

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul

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
set_option linter.unusedVariables false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
  {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R}
namespace GlobalTheory.CompanionTheory.RelKill
theorem _root_.solution (P : CH.Pairing F₁ F₂ F₃) {W V : ObjectProperty C} (k : V ≤ W) {p n m : ℕ} (h : p + n = m)
    (b : CH.Cn (W.ι ⋙ F₁) p) (x : CH.Cn (W.ι ⋙ F₂) n) :
    (resU F₃ k).pullC m ((pairU P W).cupC h b x) =
      (pairU P V).cupC h ((resU F₁ k).pullC p b) ((resU F₂ k).pullC n x) := rfl
end GlobalTheory.CompanionTheory.RelKill
