-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Coproduct.coproduct_low_and_coface
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:22.342133+00:00
-- url     : https://prove2.me/submissions/627ec74e-ad80-4108-ba0a-8256ab538803

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_9b.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveAlgebraMapZero
import Theorems.hex_82.hex_ce.Thm_GlobalTheory_CompanionTheory_Coproduct_bijective_algebraMap_zero
import Theorems.hex_19.hex_a8.Thm_GlobalTheory_CompanionTheory_Coproduct_bijective_one
import Theorems.hex_ef.hex_ae.Thm_GlobalTheory_CompanionTheory_Coproduct_exists_coface

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Coproduct
namespace GlobalTheory.CompanionTheory.Coproduct
theorem _root_.solution : ∀ (A : Type) [CommRing A](B : Type) [CommRing B] [Algebra A B] (K : ℕ → Type) [∀ n, CommRing (K n)] [∀ n, Algebra A (K n)] (ι : ∀ n, Fin n → (B →ₐ[A] K n)), (∀ n, IsWP (ι n)) → Function.Bijective (algebraMap A (K 0)) ∧ Function.Bijective (ι 1 0) ∧ ∃ δ : ∀ n, Fin (n + 1) → (K n →ₐ[A] K (n + 1)), ∀ n k i, (δ n k).comp (ι n i) = ι (n + 1) (k.succAbove i) := by
  intro A _ B _ _ K _ _ ι h
  exact ⟨bijective_algebraMap_zero (h 0), bijective_one (h 1), exists_coface K ι h⟩
end GlobalTheory.CompanionTheory.Coproduct
