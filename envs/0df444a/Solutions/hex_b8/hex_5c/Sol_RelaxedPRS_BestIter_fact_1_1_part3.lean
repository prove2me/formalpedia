-- Prove2me | solution 1 for RelaxedPRS.BestIter.fact_1_1_part3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:55:40.343309+00:00
-- url     : https://prove2.me/submissions/937d9d64-7496-467b-97bb-086756b57bb5

import Mathlib
import Definitions.hex_e9.hex_0f.Def_ThreeOpSplitting_ConvexRates_Problem
import Definitions.hex_96.hex_c2.Def_MoreauProx_Characterization_GammaZero
import Definitions.hex_0e.hex_1c.Def_RelaxedPRS_BestIter_Setting
open ThreeOpSplitting.ConvexRates MoreauProx.Characterization Filter

theorem solution (lam a : ℕ → ℝ) (hlam : ∀ j, 0 ≤ lam j) (ha : ∀ j, 0 ≤ a j)
    (hsum : Summable (fun i => lam i * a i)) :
    Antitone (fun k : ℕ => (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one a) ∧
    (∀ k : ℕ, RelaxedPRS.StrongCvx.Lam lam k * (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one a ≤
      ∑' i, lam i * a i) ∧
    ((∃ c : ℝ, 0 < c ∧ ∀ j, c ≤ lam j) →
      (fun k : ℕ => (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one a) =o[atTop]
        (fun k : ℕ => 1 / (RelaxedPRS.StrongCvx.Lam lam k - RelaxedPRS.StrongCvx.Lam lam ((k + 1) / 2)))) := by
  set m : ℕ → ℝ := fun k => (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one a with hm
  have hle : ∀ k i, i ∈ Finset.range (k + 1) → m k ≤ a i := fun k i hi =>
    Finset.inf'_le _ hi
  have hm0 : ∀ k, 0 ≤ m k := fun k => by
    simp only [hm]; exact (Finset.le_inf'_iff _ _).2 (fun i _ => ha i)
  have hf0 : ∀ i, 0 ≤ lam i * a i := fun i => mul_nonneg (hlam i) (ha i)
  have key : ∀ (k : ℕ) (s : Finset ℕ), s ⊆ Finset.range (k + 1) →
      (∑ i ∈ s, lam i) * m k ≤ ∑ i ∈ s, lam i * a i := by
    intro k s hs
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hle k i (hs hi)) (hlam i)
  refine ⟨?_, ?_, ?_⟩
  · intro j k hjk
    exact Finset.inf'_mono _ (Finset.range_subset_range.2 (by omega)) _
  · intro k
    calc RelaxedPRS.StrongCvx.Lam lam k * m k
        ≤ ∑ i ∈ Finset.range (k + 1), lam i * a i := key k _ le_rfl
      _ ≤ ∑' i, lam i * a i := hsum.sum_le_tsum _ (fun i _ => hf0 i)
  · rintro ⟨c, hc, hcl⟩
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have ht := tendsto_sum_nat_add (fun i => lam i * a i)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ht) ε hε
    filter_upwards [eventually_ge_atTop (2 * N + 2)] with k hk
    set h := (k + 1) / 2 with hh
    have hdec : RelaxedPRS.StrongCvx.Lam lam k - RelaxedPRS.StrongCvx.Lam lam h
        = ∑ i ∈ Finset.range (k - h), lam (h + 1 + i) := by
      unfold RelaxedPRS.StrongCvx.Lam
      have : k + 1 = (h + 1) + (k - h) := by omega
      rw [this, Finset.sum_range_add]; ring
    have hdpos : 0 < ∑ i ∈ Finset.range (k - h), lam (h + 1 + i) := by
      apply Finset.sum_pos (fun i _ => lt_of_lt_of_le hc (hcl _))
      exact ⟨0, Finset.mem_range.2 (by omega)⟩
    have hsub : (∑ i ∈ Finset.range (k - h), lam (h + 1 + i)) * m k
        ≤ ∑ i ∈ Finset.range (k - h), lam (h + 1 + i) * a (h + 1 + i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hle k _ (Finset.mem_range.2 (by
          have := Finset.mem_range.1 hi; omega))) (hlam _)
    have htail : ∑ i ∈ Finset.range (k - h), lam (h + 1 + i) * a (h + 1 + i)
        ≤ ∑' i, lam (i + (h + 1)) * a (i + (h + 1)) := by
      have hs : Summable (fun i => lam (i + (h + 1)) * a (i + (h + 1))) :=
        (summable_nat_add_iff (h + 1)).2 hsum
      calc _ = ∑ i ∈ Finset.range (k - h), lam (i + (h + 1)) * a (i + (h + 1)) := by
              refine Finset.sum_congr rfl fun i _ => ?_; rw [add_comm (h+1) i]
        _ ≤ _ := hs.sum_le_tsum _ (fun i _ => hf0 _)
    have hNk := hN (h + 1) (by omega)
    rw [Real.dist_eq, sub_zero] at hNk
    have hT : ∑' i, lam (i + (h + 1)) * a (i + (h + 1)) < ε := lt_of_le_of_lt (le_abs_self _) hNk
    rw [hdec, Real.norm_of_nonneg (hm0 k), Real.norm_of_nonneg (by positivity), mul_one_div,
      le_div_iff₀ hdpos, mul_comm]
    linarith
