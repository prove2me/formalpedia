-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZig.res_bm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:57:15.993132+00:00
-- url     : https://prove2.me/submissions/94d7b30e-697c-4477-87e4-e7901438fa06

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_9b.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvMemOf
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZigzagCompat
import Definitions.hex_9a.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegOneSmulCancel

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
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZig
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.ConeZig
theorem _root_.solution {U V T : ObjectProperty C} (h : V ≤ U) (h' : T ≤ V) (h'' : T ≤ U) (l : Ch A V 1) {q : ℕ} (x : Ch A U q) :
    resB A h' (bm h l q x) = bm h'' (resB A h' l) q x := rfl
end GlobalTheory.CompanionTheory.ConeZig
