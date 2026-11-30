-- Prove2me | solution 1 for PositivityTheory.Xgp.poly_towt_bound.gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:29:16.004793+00:00
-- url     : https://prove2.me/submissions/5a22d380-5a5a-4157-a4cd-f69dc314c8b5

import Mathlib
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_1a.hex_01.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPolyTowtBound
import Theorems.hex_0c.hex_dc.Thm_PositivityTheory_Xgp_poly_towt_bound_abs_coeff_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.poly_towt_bound
namespace PositivityTheory.Xgp.poly_towt_bound
theorem _root_.solution {σ : Type} [Fintype σ] (f : σ → MvPolynomial σ ℝ) (hf : ∀ i, (f i).IsHomogeneous 1) (n : ℕ) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ (Q : MvPolynomial σ ℝ) (M : ℝ), Q.IsHomogeneous n →
      (aeval f Q).IsHomogeneous n ∧ ((∀ m, |coeff m Q| ≤ M) → ∀ m, |coeff m (aeval f Q)| ≤ Cst * M) := by
  classical
  let S : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := σ) n).toFinset
  let B : (σ →₀ ℕ) → ℝ := fun d =>
    ∑ e ∈ (aeval f (monomial d (1 : ℝ))).support, |coeff e (aeval f (monomial d (1 : ℝ)))|
  have hB : ∀ d, 0 ≤ B d := fun d => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ d ∈ S, B d, Finset.sum_nonneg fun d _ => hB d, fun Q M hQ => ⟨?_, fun hM m => ?_⟩⟩
  · simpa using hQ.aeval f hf
  · have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have hsub : Q.support ⊆ S := by
      intro d hd
      simp only [S, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      by_contra hne
      exact (mem_support_iff.mp hd) (hQ.coeff_eq_zero (by omega))
    have e : coeff m (aeval f Q) = ∑ d ∈ Q.support, coeff d Q * coeff m (aeval f (monomial d (1 : ℝ))) := by
      conv_lhs => rw [Q.as_sum]
      rw [map_sum, coeff_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← coeff_C_mul]
      congr 1
      have : monomial d (coeff d Q) = C (coeff d Q) * monomial d (1 : ℝ) := by
        rw [C_mul_monomial, mul_one]
      rw [this, map_mul, aeval_C]
      rfl
    rw [e]
    calc _ ≤ ∑ d ∈ Q.support, |coeff d Q * coeff m (aeval f (monomial d (1 : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Q.support, B d * M := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [abs_mul, mul_comm]
          exact mul_le_mul (abs_coeff_le _ m) (hM d) (abs_nonneg _) (hB d)
      _ ≤ ∑ d ∈ S, B d * M :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => mul_nonneg (hB d) hM0
      _ = _ := by rw [Finset.sum_mul]
end PositivityTheory.Xgp.poly_towt_bound
