-- Prove2me | solution 1 for GlobalTheory.T.regular_fibre_of_lifted_partialDerivations
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:33:20.969901+00:00
-- url     : https://prove2.me/submissions/d7c930ea-1ced-4858-b408-355405cacfd0

import Mathlib
import Definitions.hex_7d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFibreOfLiftedPartialDerivations
import Mathlib
import Definitions.hex_30.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularFibreOfLiftedPartialDerivationsStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_71.hex_f5.Thm_GlobalTheory_regularFibre_of_liftedPartialDerivations


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsRegularRing Λ] [PerfectField (FractionRing Λ)] (σ : Type) [Finite σ] (B K : Type) [CommRing B] [IsRegularRing B] [Algebra (MvPolynomial σ Λ) B] [Field K] [Algebra (MvPolynomial σ Λ) K] [Algebra.EssFiniteType (MvPolynomial σ Λ) K], (∀ a : Λ, algebraMap (MvPolynomial σ Λ) K (MvPolynomial.C a) = 0 → a = 0) → (∀ s : σ, ∃ D : Derivation ℤ B B, ∀ x, D (algebraMap (MvPolynomial σ Λ) B x) = algebraMap (MvPolynomial σ Λ) B (MvPolynomial.pderiv s x)) → IsRegularRing (B ⊗[MvPolynomial σ Λ] K) := by
  first | exact @GlobalTheory.regularFibre_of_liftedPartialDerivations | exact GlobalTheory.regularFibre_of_liftedPartialDerivations | (intros; apply GlobalTheory.regularFibre_of_liftedPartialDerivations <;> assumption)
end _root_.GlobalTheory.T
