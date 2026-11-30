-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeCech.resB_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:50:56.559982+00:00
-- url     : https://prove2.me/submissions/61fcfe3c-414e-42bc-b918-6897ebe9748a

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Theorems.hex_5e.hex_de.Thm_CrystallineSemistableComparison_Auxff_term_pull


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeCech
variable {R : Type} [CommRing R] {D : Type 1} [Category.{0} D] (A : D ⥤ CommAlgCat.{0} R)
variable {C : Type 1} [Category.{0} C] (A : C ⥤ CommAlgCat.{0} R) {U V : ObjectProperty C}
namespace GlobalTheory.CompanionTheory.ConeCech
theorem _root_.solution (h : V ≤ U) {p q n : ℕ} (e : p + q = n) (a : CH.Cn (CH.modF (U.ι ⋙ A)) p) (b : CH.Cn (CH.modF (U.ι ⋙ A)) q) :
    resB A h ((CH.mulP _).cupC e a b) = (CH.mulP _).cupC e (resB A h a) (resB A h b) := by
  funext s
  rw [Auxff.cupC_apply]
  exact congrArg₂ (fun x y => (CH.mulP _).μ _ x y) (Auxff.term_pull (resM A h) s a _ _) (Auxff.term_pull (resM A h) s b _ _)
end GlobalTheory.CompanionTheory.ConeCech
