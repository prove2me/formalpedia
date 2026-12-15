-- Prove2me | solution 1 for WassermanFaust.covariance_H_of_indep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:10:38.304431+00:00
-- url     : https://prove2.me/submissions/9c33d58b-2bdb-4fa4-81df-169438c8e43a

import Mathlib
import Definitions.hex_36.hex_3e.Def_WF_Bernoulli
import Theorems.hex_55.hex_8b.Thm_HollandLeinhardt_integral_H_mul_H
import Theorems.hex_98.hex_a1.Thm_WassermanFaust_sum_pairs_of_indep

section
open Finset MeasureTheory ProbabilityTheory

namespace HollandLeinhardt

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

section Indicators

variable {μ k cls}
variable (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
include hcls

omit hcls [MeasurableSpace Ω] in
lemma H_eq_sum (u : ι) :
    H k cls u = fun ω => ∑ K ∈ subsets V k, {ω | cls ω K = u}.indicator (1 : Ω → ℝ) ω := by
  classical
  ext ω
  simp only [H, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [Finset.sum_boole]

lemma memLp_H [IsProbabilityMeasure μ] (u : ι) (p : ENNReal) : MemLp (H k cls u) p μ := by
  rw [H_eq_sum]
  exact memLp_finsetSum _ fun K _ => (memLp_const 1).indicator (hcls K u)

lemma integral_H [IsProbabilityMeasure μ] (u : ι) :
    μ[H k cls u] = ∑ K ∈ subsets V k, P μ cls K u := by
  rw [H_eq_sum, integral_finsetSum _ fun K _ =>
    ((integrable_const 1).indicator (hcls K u))]
  refine sum_congr rfl fun K _ => ?_
  rw [integral_indicator_one (hcls K u)]; rfl

end Indicators

end HollandLeinhardt
end

open Finset MeasureTheory ProbabilityTheory HollandLeinhardt
open WassermanFaust
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
theorem solution (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u}) (q : ι → ℝ)
    (hP : ∀ K ∈ subsets V k, ∀ u, P μ cls K u = q u)
    (hP₂ : ∀ K ∈ subsets V k, ∀ L ∈ subsets V k, K ≠ L → ∀ u v,
      P2 μ cls K L u v = q u * q v) {u v : ι} (huv : u ≠ v) :
    cov[H k cls u, H k cls v; μ] = -((Fintype.card V).choose k * (q u * q v)) := by
  rw [covariance_eq_sub (memLp_H hcls u 2) (memLp_H hcls v 2), integral_H_mul_H hcls,
    integral_H hcls, integral_H hcls, sum_pairs_of_indep μ k cls q hP₂]
  have hdiag : ∀ K ∈ subsets V k, P2 μ cls K K u v = 0 := fun K _ => by
    have : {ω | cls ω K = u ∧ cls ω K = v} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl; exact huv
    simp only [P2, this, measureReal_empty]
  rw [sum_congr rfl hdiag, sum_const_zero, sum_congr rfl fun K hK => hP K hK u,
    sum_congr rfl fun K hK => hP K hK v]
  simp only [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos ((Fintype.card V).choose k) with h | h
  · simp [h]
  · rw [Nat.cast_sub h]; push_cast; ring
