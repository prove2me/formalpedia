-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZig.res_LL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:02:18.572025+00:00
-- url     : https://prove2.me/submissions/11f211f0-9e3a-45a6-a84a-94c55c182a6e

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_9b.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvMemOf
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZigzagCompat
import Definitions.hex_9a.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegOneSmulCancel
import Theorems.hex_8a.hex_1e.Thm_GlobalTheory_CompanionTheory_ConeZig_resB_resB
import Theorems.hex_1a.hex_9b.Thm_GlobalTheory_CompanionTheory_ConeZig_resB_sub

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
variable {N : ℕ} {W : Fin N → ObjectProperty C} (b : ∀ α, Ch A (W α) 1)
namespace GlobalTheory.CompanionTheory.ConeZig
theorem _root_.solution {m m' : ℕ} (i : Idx m N) (i' : Idx m' N) (h : capT W i.1 ≤ capT W i'.1) (a' c' : Fin m') (a c : Fin m)
    (ha : i'.1 a' = i.1 a) (hc : i'.1 c' = i.1 c) : resB A h (LL b i' a' c') = LL b i a c := by
  rw [LL, LL, resB_sub, resB_resB _ _ (h.trans (capT_at i' a')), resB_resB _ _ (h.trans (capT_at i' c'))]
  exact congrArg₂ (· - ·) (x_congr b ha _ _) (x_congr b hc _ _)
end GlobalTheory.CompanionTheory.ConeZig
