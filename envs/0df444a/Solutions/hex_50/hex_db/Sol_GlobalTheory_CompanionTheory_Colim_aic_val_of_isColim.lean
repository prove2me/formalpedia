-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Colim.aic_val_of_isColim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:33:54.191654+00:00
-- url     : https://prove2.me/submissions/ec52faa2-c4d0-4864-a447-7f179d52fb1a

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_a2.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AicValOfIsColim
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_CompanionTheory_Colim_aic_of_isColim
import Theorems.hex_b6.hex_60.Thm_GlobalTheory_CompanionTheory_Colim_val_of_isColim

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Colim
namespace GlobalTheory.CompanionTheory.Colim
theorem _root_.solution : ∀ (A : Type) [CommRing A] (π : A) (G : ℕ → Type) [∀ n, CommRing (G n)] [∀ n, Algebra A (G n)] (f : ∀ n, G n →ₐ[A] G (n + 1))(L : Type) [CommRing L] [Algebra A L] (ι : ∀ n, G n →ₐ[A] L), IsColim f ι → (∀ n, AICm (f n : G n →+* G (n + 1))) → (∀ n, VALm (algebraMap A (G n) π) (f n : G n →+* G (n + 1))) → AIC L ∧ VAL (algebraMap A L π) :=
  fun _ _ π _ _ _ _ _ _ _ _ hc hA hV => ⟨aic_of_isColim hc hA, val_of_isColim π hc hV⟩
end GlobalTheory.CompanionTheory.Colim
