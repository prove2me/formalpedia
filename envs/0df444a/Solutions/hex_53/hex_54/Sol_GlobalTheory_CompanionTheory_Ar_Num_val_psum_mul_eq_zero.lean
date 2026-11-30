-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.val_psum_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:24:01.865822+00:00
-- url     : https://prove2.me/submissions/5943c2c0-bd8b-4910-b09d-ed5e9a0d0336

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_74.hex_02.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycNumIntAndComb
import Definitions.hex_fc.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleNumberMulExpandStatement
import Definitions.hex_6c.hex_47.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CycleNumberRenameStatement
import Definitions.hex_d0.hex_59.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FibreComponentDivisorPropertiesStatement
import Definitions.hex_fb.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalPairPowerSumVanish
import Theorems.hex_23.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Num_classList_length_of_mem_support
import Theorems.hex_50.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Num_sum_X_inr_pow_eq
import Theorems.hex_84.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Num_cycNum_int_and_comb
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_T_cycle_number_mul_expand
import Theorems.hex_ab.hex_70.Thm_GlobalTheory_T_cycle_number_rename
import Theorems.hex_a9.hex_b2.Thm_GlobalTheory_T_fibre_component_divisor_properties


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ → ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι O)) (d : ℕ), IsModelOver P d → ∀ (σ : Type) [Fintype σ] (T : LocPair ι O σ), T.IsVert P ϖ → ∀ (r : ℕ) (e : Fin r → σ), PowerSumsVanish P d (T.x' ∘ e) → ∀ k m : ℕ, 1 ≤ k → k + m = d → ∀ Gs : σ → MvPolynomial (σ ⊕ σ) ℝ, (∀ i, (Gs i).IsHomogeneous m) → T.val P (fun i => (∑ a, X (Sum.inr (e a)) ^ k) * Gs i) = 0 := by
  intro O _ _ _ ϖ hϖ K _ _ ι _ P d hP σ _ T hT r e hv k m hk hkm Gs hGs
  have hfib := (GlobalTheory.T.fibre_component_divisor_properties O ϖ hϖ K ι P d hP).2.2
  unfold LocPair.val
  refine Finset.sum_eq_zero fun i _ => ?_
  have hZc : ∀ W, ratDiv P (T.f i) (T.g i) W ≠ 0 → IsFibreComp P W := hfib _ _ _ (hT i)
  have hfin : (Function.support (ratDiv P (T.f i) (T.g i))).Finite := by
    refine (Ideal.finite_minimalPrimes_of_isNoetherianRing (MRing ι O)
      (P ⊔ (IsLocalRing.maximalIdeal O).map (C : O →+* MRing ι O))).subset ?_
    intro W hW
    exact (hZc W hW).1
  rw [GlobalTheory.T.cycle_number_mul_expand O K ι (σ ⊕ σ) (ratDiv P (T.f i) (T.g i)) (Sum.elim T.x T.x') _ (Gs i) []]
  refine Finset.sum_eq_zero fun μ hμ => ?_
  have hlen : ((classList (Sum.elim T.x T.x') μ ++ []).length) + k = d := by
    rw [List.append_nil, classList_length_of_mem_support _ (hGs i) hμ]
    omega
  have hcomp : Sum.elim T.x T.x' ∘ (Sum.inr ∘ e) = T.x' ∘ e := by
    funext a
    simp
  rw [sum_X_inr_pow_eq, (GlobalTheory.T.cycle_number_rename).1 O K ι (Fin r) (σ ⊕ σ) (Sum.inr ∘ e), hcomp,
    (cycNum_int_and_comb O K ι (Fin r) (T.x' ∘ e) (classList (Sum.elim T.x T.x') μ ++ [])).1
      (ratDiv P (T.f i) (T.g i)) hfin (psum (Fin r) ℤ k)]
  have hzero : cycEval (fun W => classNum (T.x' ∘ e) (psum (Fin r) ℤ k)
      (classList (Sum.elim T.x T.x') μ ++ []) W) (ratDiv P (T.f i) (T.g i)) = 0 := by
    unfold cycEval
    refine finsum_eq_zero_of_forall_eq_zero fun W => ?_
    by_cases hW : ratDiv P (T.f i) (T.g i) W = 0
    · simp [hW]
    · beta_reduce
      rw [hv W (hZc W hW) k hk _ hlen, mul_zero]
  rw [hzero]
  simp
end GlobalTheory.CompanionTheory.Ar.Num
