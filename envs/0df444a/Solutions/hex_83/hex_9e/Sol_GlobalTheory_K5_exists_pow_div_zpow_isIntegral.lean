-- Prove2me | solution 1 for GlobalTheory.K5.exists_pow_div_zpow_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:35.131987+00:00
-- url     : https://prove2.me/submissions/7c0cc7d4-0544-41f7-b407-c42a818eb1e7

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_c4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatement
import Definitions.hex_03.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnramifiedIntegersAdicComplete
import Definitions.hex_b1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAbsoluteValueCompleteSpaceOfDvr
import Definitions.hex_a8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowDivPrimeZpowIntegralClosureUnit
import Theorems.hex_b7.hex_25.Thm_GlobalTheory_K5_exists_valuation_pow_eq
import Theorems.hex_27.hex_58.Thm_GlobalTheory_KLC_exists_absoluteValue_completeSpace_of_isDiscreteValuationRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.K5
open Polynomial
namespace GlobalTheory.K5
theorem _root_.solution (R K Ω : Type) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω]
    [Algebra.IsAlgebraic K Ω] (π : R) (hπ : Irreducible π) (x : Ω) (hx : x ≠ 0) :
    ∃ (a : ℤ) (b : ℕ), 0 < b ∧ IsIntegral R (x ^ b / (algebraMap R Ω π) ^ a) ∧
      IsIntegral R ((algebraMap R Ω π) ^ a / x ^ b) := by
  obtain ⟨f, hna, hnt, hball, hc⟩ :=
    GlobalTheory.KLC.exists_absoluteValue_completeSpace_of_isDiscreteValuationRing R K
  obtain ⟨v, hext, hle, hpow⟩ := exists_valuation_pow_eq K Ω f hna hnt hc
  have hint : ∀ z : Ω, v z ≤ 1 → IsIntegral R z := by
    intro z hz
    have hzK : IsIntegral K z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    have hl : minpoly K z ∈ Polynomial.lifts (algebraMap R K) :=
      (Polynomial.lifts_iff_coeff_lifts _).2 fun i => (hball _).1 ((hle z).1 hz i)
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (minpoly.monic hzK)
    refine ⟨q, hqm, ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap K, hq, minpoly.aeval]
  have hR : ∀ r : R, v (algebraMap R Ω r) ≤ 1 := by
    intro r
    rw [IsScalarTower.algebraMap_apply R K Ω, ← NNReal.coe_le_coe, hext]
    exact (hball _).2 ⟨r, rfl⟩
  have hU : ∀ u : Rˣ, v (algebraMap R Ω u) = 1 := by
    intro u
    have h1 : v (algebraMap R Ω u) * v (algebraMap R Ω (u⁻¹ : Rˣ)) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    refine le_antisymm (hR _) ?_
    calc 1 = _ := h1.symm
      _ ≤ v (algebraMap R Ω u) * 1 := by gcongr; exact hR _
      _ = _ := mul_one _
  have hxK : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hinj : Function.Injective (algebraMap R Ω) := by
    rw [IsScalarTower.algebraMap_eq R K Ω]
    exact (algebraMap K Ω).injective.comp (IsFractionRing.injective R K)
  have hπ0 : v (algebraMap R Ω π) ≠ 0 :=
    (map_ne_zero v).2 ((map_ne_zero_iff _ hinj).2 hπ.ne_zero)
  have hc0 : (minpoly K x).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hxK hx
  obtain ⟨r, s, hs, hrs⟩ := IsFractionRing.div_surjective (A := R) ((minpoly K x).coeff 0)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hc0 (by rw [← hrs]; simp)
  obtain ⟨i, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hπ
  obtain ⟨j, w, rfl⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hs) hπ
  have key : v (x ^ (minpoly K x).natDegree) = v (algebraMap R Ω π ^ ((i : ℤ) - j)) := by
    have h1 : v x ^ (minpoly K x).natDegree = v (algebraMap K Ω ((minpoly K x).coeff 0)) := by
      apply NNReal.coe_injective
      rw [NNReal.coe_pow, hpow, hext]
    rw [map_pow, h1, ← hrs, map_div₀, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, map_zpow₀, zpow_sub₀ hπ0]
    simp [hU]
  have hx0 : v (x ^ (minpoly K x).natDegree) ≠ 0 := (map_ne_zero v).2 (pow_ne_zero _ hx)
  refine ⟨(i : ℤ) - j, (minpoly K x).natDegree, minpoly.natDegree_pos hxK, hint _ ?_, hint _ ?_⟩
  · rw [map_div₀, ← key, div_self hx0]
  · rw [map_div₀, ← key, div_self hx0]
end GlobalTheory.K5
