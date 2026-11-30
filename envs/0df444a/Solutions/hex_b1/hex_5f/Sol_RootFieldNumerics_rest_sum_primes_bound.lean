-- Prove2me | solution 1 for RootFieldNumerics.rest_sum_primes_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:04:08.09213+00:00
-- url     : https://prove2.me/submissions/469e89c7-ce94-4d26-ae7a-cdf83f796262

import Definitions.hex_77.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PrimeWeightEqZeroOfLt
import Definitions.hex_cb.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PRestInnerTsumBound
import Definitions.hex_af.hex_04.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LieTermFlagBoundStatement
import Definitions.hex_33.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagDegreeWeightFormulaStatement
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_83.hex_86.Def_Development_WeilBound_CoreStatements_FlagImmersions_TwoMulThreePowLeFactorial
import Theorems.hex_b3.hex_d0.Thm_RootFieldNumerics_rest_term_prime_bound
import Theorems.hex_a7.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_ChebyshevThetaBound_intersectionNumber_baseChange_1e58a3fff588
import Theorems.hex_65.hex_15.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Elem_primeWeight_nonneg_6255b916e79a
import Theorems.hex_7c.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_Elem_prime_partial_le_66a4bd05bbf2
import Theorems.hex_b7.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_ExponentialTail_intersectionNumber_baseChange_69f6990adeee
import Theorems.hex_a6.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_GeometricTail_intersectionNumber_baseChange_cf5b94796824
import Theorems.hex_97.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_IntegerLogSquareTail_intersectionNumber_baseChange_ca98df2fb43b
import Theorems.hex_97.hex_49.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_PrimeLogSquareTail_intersectionNumber_baseChange_8bf873d99c93
import Theorems.hex_88.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestConstants_intersectionNumber_baseChange_3cbe9c9bc2bd
import Theorems.hex_6e.hex_13.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_RestInnerTsumBound_proof_ac904daf09ed
import Theorems.hex_58.hex_64.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SmallRankBound_intersectionNumber_baseChange_63d64eced049
import Theorems.hex_12.hex_48.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_SmallRankWeakHypothesis_intersectionNumber_baseChange_46cb8718a615
import Theorems.hex_05.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_XBound_intersectionNumber_baseChange_3674cb61fc35
import Theorems.hex_23.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_XOverPrime_intersectionNumber_baseChange_8ed2297f9f86


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics
open GroundTheory.Heights₂.Heights.RestTerms (RestInnerTsumBound.proof)
open GroundTheory.Heights₂.Heights.RestTerms.Elem (primeWeight primeWeight_nonneg prime_partial_le)
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace RootFieldNumerics
theorem _root_.solution (j : ℕ) (bad : Finset ℕ) (frob : ℕ → Ψ → ℕ → Ψ ⊕ Ψ) (B : ℕ) (τ : Ψ) (k : ℕ) (Q : RP Ψ N)
    (M b : ℝ) (hb : 0 < b) (hB : b < B + 1) (hk : 2 ≤ k)
    (hM : ∀ σ, |k * degFl (pLie j (k - 1) σ * Q)| ≤ M) :
    |restSum j bad frob B τ k Q| ≤ M * (5.56 / b ^ (k - 1)) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (Sum.inl τ))
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  set K : ℝ := M * 2 / b ^ m with hK
  have hK0 : 0 ≤ K := by positivity
  set w : ℕ → ℝ := fun i => K * (primeWeight b i / (i : ℝ) ^ 2) with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => mul_nonneg hK0 (div_nonneg (primeWeight_nonneg b i) (by positivity))
  have hpart : ∀ n, ∑ i ∈ Finset.range n, w i ≤ K * (2 * Real.log 4 / b) := fun n => by
    simp only [hw]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (prime_partial_le b hb n) hK0
  have hws : Summable w := summable_of_sum_range_le hw0 hpart
  have hle : ∀ p : ℕ, ‖(if p.Prime ∧ B < p ∧ p ∉ bad then restTerm j p (frob p τ) (m + 2) Q else 0)‖ ≤ w p := by
    intro p
    split_ifs with h
    · have hbp : b < p := by
        have : (B : ℝ) + 1 ≤ p := by exact_mod_cast h.2.1
        linarith
      have hpw : primeWeight b p = Real.log p := by simp [primeWeight, h.1, hbp]
      have hp0 : (0 : ℝ) < p := hb.trans hbp
      have hl := Real.log_natCast_nonneg p
      rw [Real.norm_eq_abs]
      refine (rest_term_prime_bound j p _ _ Q M h.1.two_le hk hM).trans ?_
      simp only [hw, hK, hpw]
      have h1 : b ^ m ≤ (p : ℝ) ^ m := pow_le_pow_left₀ hb.le hbp.le m
      calc Real.log p * (M * (2 * ((p : ℝ) ^ (m + 2))⁻¹)) = M * 2 / (p : ℝ) ^ m * (Real.log p / (p : ℝ) ^ 2) := by
            field_simp
            ring
        _ ≤ M * 2 / b ^ m * (Real.log p / (p : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1
    · simpa using hw0 p
  have h2 := tsum_of_norm_bounded hws.hasSum hle
  rw [Real.norm_eq_abs] at h2
  refine h2.trans ((Real.tsum_le_of_sum_range_le hw0 hpart).trans ?_)
  have h4 : 2 * Real.log 4 ≤ 2.78 := (GroundTheory.Heights₂.Heights.RestTerms.RestConstants.intersectionNumber_baseChange).1
  calc K * (2 * Real.log 4 / b) ≤ K * (2.78 / b) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 hb.le) hK0
    _ = M * (5.56 / b ^ (m + 2 - 1)) := by
        rw [hK, show m + 2 - 1 = m + 1 by omega, pow_succ]
        field_simp
        ring
end RootFieldNumerics
