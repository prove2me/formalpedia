-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZig.bm_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:57:36.859187+00:00
-- url     : https://prove2.me/submissions/a1b2cc31-9b5a-4ec0-8da3-c946d645c068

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
theorem _root_.solution {ι : Type} {f : ι → ObjectProperty C} {V : ObjectProperty C} {q : ℕ} (x : ∀ i, Ch A (f i) q)
    {i i' : ι} (e : i = i') (h : V ≤ f i) (h' : V ≤ f i') (l : Ch A V 1) : bm h l q (x i) = bm h' l q (x i') := by
  subst e; rfl
end GlobalTheory.CompanionTheory.ConeZig
