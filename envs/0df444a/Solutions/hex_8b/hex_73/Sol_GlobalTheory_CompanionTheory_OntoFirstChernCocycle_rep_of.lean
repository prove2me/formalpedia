-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoFirstChernCocycle.rep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:24:21.749797+00:00
-- url     : https://prove2.me/submissions/d61508c7-3772-409f-b3ce-897b90654e68

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_38.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PderivComp1PtZeroEqZero
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_CatH_DSq_d_d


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
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoFirstChernCocycle
universe v u
variable {R : Type} [CommRing R] {E : Type u} [Category.{v} E] {H : E ⥤ CommAlgCat.{0} R} (a b : IdF H)
namespace GlobalTheory.CompanionTheory.OntoFirstChernCocycle
theorem _root_.solution (x : CH.Cn (sq a b) 1) (hx : CH.d (sq a b) 1 x = 0) (j : CH.Cn (sq a b) 0)
    (z : ∀ s : ComposableArrows E 1, H.obj (s.obj (Fin.last 1)))
    (h : ∀ s, (show sqM a b _ from (x - CH.d (sq a b) 0 j) s).1 = Ideal.Quotient.mk _ (z s)) :
    Rep a b z ((CH.cx (sq a b)).cls x hx) := by
  have hf : CH.d (sq a b) 1 (x - CH.d (sq a b) 0 j) = 0 := by
    rw [map_sub, hx, CH.d_d, sub_zero]
  refine ⟨x - CH.d (sq a b) 0 j, hf, ?_, h⟩
  refine (Submodule.Quotient.eq _).2 ?_
  change x - (x - CH.d (sq a b) 0 j) ∈ LinearMap.range (CH.d (sq a b) 0)
  exact ⟨j, by abel⟩
end GlobalTheory.CompanionTheory.OntoFirstChernCocycle
