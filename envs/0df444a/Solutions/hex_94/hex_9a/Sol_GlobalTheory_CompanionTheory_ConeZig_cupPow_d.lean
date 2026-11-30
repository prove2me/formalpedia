-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZig.cupPow_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:57:40.795645+00:00
-- url     : https://prove2.me/submissions/53c97729-d6cb-42e9-8475-23ba1b616b3d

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
variable {N : ℕ} {W : Fin N → ObjectProperty C} (b : ∀ α, Ch A (W α) 1)
variable {V : ObjectProperty C} (hWV : ∀ α, W α ≤ V) (z : Ch A V 2)
namespace GlobalTheory.CompanionTheory.ConeZig
theorem _root_.solution (A' : (V.FullSubcategory) ⥤ CommAlgCat.{0} R) (z : CH.Cn (CH.modF A') 2) (hz : CH.d _ 2 z = 0) (k : ℕ) :
    CH.d _ (2 * k) (cupPowC A' z k) = 0 := by
  induction k with
  | zero =>
    funext s
    change ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • (A'.map (GlobalTheory.CatH.toLast i s)).hom 1 = (0 : A'.obj _)
    rw [Fin.sum_univ_two, map_one, map_one]
    simp
  | succ k ih =>
    change CH.d _ _ ((CH.mulP A').cupC _ (cupPowC A' z k) z) = 0
    rw [CrystallineSemistableComparison.P.leibniz, ih, hz]
    simp
end GlobalTheory.CompanionTheory.ConeZig
