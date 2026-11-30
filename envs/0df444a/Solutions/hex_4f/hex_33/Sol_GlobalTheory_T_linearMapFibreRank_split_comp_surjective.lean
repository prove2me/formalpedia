-- Prove2me | solution 1 for GlobalTheory.T.linearMapFibreRank_split_comp_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:23:58.42923+00:00
-- url     : https://prove2.me/submissions/67318bf7-f51e-46b9-aaa0-6433dabc7ca7

import Mathlib
import Definitions.hex_b8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearMapFibreRankSplitCompSurjective
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_b5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearMapFibreRankSplitCompSurjectiveStatement
import Theorems.hex_94.hex_d4.Thm_GlobalTheory_FibreRanks_fibre_ranks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Coalgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.HTPair
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] (M : Type) [AddCommGroup M] [Module O M] (N : Type) [AddCommGroup N] [Module O N] (K : Type) [AddCommGroup K] [Module O K] [Module.Finite O M] [Module.Finite O N] (f : M →ₗ[O] N), (∀ (ρ : N →ₗ[O] M), (∀ m, ρ (f m) = m) → ∀ q, fibreRank f q = fibreDim M q) ∧ (∀ (g : N →ₗ[O] K) (q : PrimeSpectrum O), fibreRank g q = fibreDim N q → fibreRank (g ∘ₗ f) q = fibreRank f q) ∧ ((∀ q, fibreRank f q = fibreDim N q) → Function.Surjective f) ∧ (∀ [Module.Free O M] (q : PrimeSpectrum O), fibreDim M q = Module.finrank O M) := by
  first | exact @GlobalTheory.FibreRanks.fibre_ranks | exact GlobalTheory.FibreRanks.fibre_ranks | (intros; apply GlobalTheory.FibreRanks.fibre_ranks <;> assumption)
end _root_.GlobalTheory.T
