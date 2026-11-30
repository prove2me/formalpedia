-- Prove2me | solution 1 for GlobalTheory.exists_separable_normalisation_reduced_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:12:44.342049+00:00
-- url     : https://prove2.me/submissions/bc1d1a38-2909-4168-86ce-40c37c6a4f1a

import Mathlib
import Definitions.hex_07.hex_f5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_KaehlerPlace
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_cb.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReducedFibresAlmostAllOfSeparableDedekindCurveStatement
import Definitions.hex_cb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoetherNormalizationFiniteAevalPowAddStatement
import Definitions.hex_e9.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparableNormalisationReducedFibres
import Theorems.hex_a0.hex_47.Thm_GlobalTheory_ringKrullDim_eq_one_of_isDedekindDomain_of_not_isField
import Theorems.hex_25.hex_87.Thm_GlobalTheory_exists_aeval_finite_of_ringKrullDim_eq_one
import Theorems.hex_74.hex_43.Thm_GlobalTheory_aeval_injective_of_finite_of_not_isField
import Theorems.hex_ba.hex_87.Thm_GlobalTheory_exists_D_algebraMap_fractionRing_ne_zero
import Theorems.hex_21.hex_56.Thm_GlobalTheory_isFunctionField_fractionRing_of_ringKrullDim_eq_one
import Theorems.hex_90.hex_8e.Thm_GlobalTheory_T_noether_normalization_finite_aeval_pow_add
import Theorems.hex_df.hex_6b.Thm_GlobalTheory_T_reduced_fibres_almost_all_of_separable_dedekind_curve
import Theorems.hex_d5.hex_29.Thm_GroundTheory_Arith_SchemeCoh_isSeparable_of_D_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GroundTheory.FunctionField GroundTheory.Arith.SchemeCoh KaehlerDifferential
namespace GlobalTheory
theorem _root_.solution : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A], ¬ IsField A → ∃ y : A, (Polynomial.aeval (R := k) y).Finite ∧ ∃ δ : k[X], δ ≠ 0 ∧ ∀ α : k, δ.eval α ≠ 0 → ∀ Q : Ideal A, Q.IsMaximal → y - algebraMap k A α ∉ Q ^ 2 := by
  intro k A _ _ _ _ _ _ hA
  have hdim : ringKrullDim A = 1 := ringKrullDim_eq_one_of_isDedekindDomain_of_not_isField A hA
  haveI : IsFunctionField k (FractionRing A) :=
    isFunctionField_fractionRing_of_ringKrullDim_eq_one k A hdim
  obtain ⟨t, ht⟩ := exists_aeval_finite_of_ringKrullDim_eq_one k A hdim
  obtain ⟨a, ha⟩ := exists_D_algebraMap_fractionRing_ne_zero k A
  have key : ∃ y : A, (Polynomial.aeval (R := k) y).Finite ∧
      D k (FractionRing A) (algebraMap A (FractionRing A) y) ≠ 0 := by
    by_cases hD : D k (FractionRing A) (algebraMap A (FractionRing A) t) = 0
    · obtain ⟨M, hM⟩ := GlobalTheory.T.noether_normalization_finite_aeval_pow_add k A t a ht
      refine ⟨t ^ M + a, hM, ?_⟩
      rw [map_add, map_pow, map_add, Derivation.leibniz_pow, hD, smul_zero, smul_zero, zero_add]
      exact ha
    · exact ⟨t, ht, hD⟩
  obtain ⟨y, hy, hDy⟩ := key
  haveI := isSeparable_of_D_ne_zero hDy
  exact ⟨y, hy, GlobalTheory.T.reduced_fibres_almost_all_of_separable_dedekind_curve k A y hy (aeval_injective_of_finite_of_not_isField k A y hy hA) this⟩
end GlobalTheory
