-- Prove2me | solution 1 for TimeScaleAvg.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T04:30:52.37302+00:00
-- url     : https://prove2.me/submissions/b2e3b9c2-58b4-4d57-a878-ef7bbef5db71

import Mathlib

open Filter Topology MeasureTheory

theorem solution {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 < p) {a : ℝ → ℝ}
    (ha_nonneg : ∀ s ∈ Set.Ici δ, 0 ≤ a s) (ha : Tendsto a atTop (𝓝 0))
    (hint : ∀ s ∈ Set.Ici δ, IntegrableOn (fun u => u ^ (p - 1) * a u) (Set.Icc δ s)) :
    Tendsto (fun s => (1 / s ^ p) * ∫ u in δ..s, u ^ (p - 1) * a u) atTop (𝓝 0) := by
  have _ := hδ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp ha (p * ε / 2) (by positivity)
  let M : ℝ := max (max δ 1) M₀
  have hδM : δ ≤ M := le_trans (le_max_left δ 1) (le_max_left _ _)
  have h1M : 1 ≤ M := le_trans (le_max_right δ 1) (le_max_left _ _)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one h1M
  have hM₀M : M₀ ≤ M := le_max_right _ _
  have ha_small : ∀ u, M ≤ u → a u ≤ p * ε / 2 := by
    intro u hu
    have hdist : dist (a u) 0 < p * ε / 2 := hM₀ u (le_trans hM₀M hu)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self (a u)).trans hdist.le
  let C : ℝ := ∫ u in δ..M, u ^ (p - 1) * a u
  have hCnonneg : 0 ≤ C := by
    refine intervalIntegral.integral_nonneg hδM ?_
    intro u hu
    exact mul_nonneg (Real.rpow_nonneg (hδ.trans hu.1) _) (ha_nonneg u hu.1)
  obtain ⟨S₁, hS₁⟩ := Filter.eventually_atTop.mp
    ((Filter.tendsto_atTop.mp (tendsto_rpow_atTop hp)) (2 * (C + 1) / ε + 1))
  refine ⟨max M S₁, fun s hs => ?_⟩
  have hMs : M ≤ s := le_trans (le_max_left M S₁) hs
  have hS₁s : S₁ ≤ s := le_trans (le_max_right M S₁) hs
  have hδs : δ ≤ s := hδM.trans hMs
  have hspos : 0 < s := hMpos.trans_le hMs
  have hsppos : 0 < s ^ p := Real.rpow_pos_of_pos hspos p
  have hsp_gt : 2 * (C + 1) / ε < s ^ p := lt_of_lt_of_le (lt_add_one _) (hS₁ s hS₁s)
  have hC_div : C / s ^ p < ε / 2 := by
    have hmul : 2 * (C + 1) < ε * s ^ p := by
      have h1 := mul_lt_mul_of_pos_left hsp_gt hε
      rwa [mul_div_cancel₀ _ hε.ne'] at h1
    rw [div_lt_div_iff₀ hsppos zero_lt_two]
    linarith
  have hi1 : IntervalIntegrable (fun u => u ^ (p - 1) * a u) volume δ M :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδM).mpr
      ((hint M hδM).mono_set Set.Ioc_subset_Icc_self)
  have hi2 : IntervalIntegrable (fun u => u ^ (p - 1) * a u) volume M s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hMs).mpr
      ((hint s hδs).mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hδM)))
  have hsplit : ∫ u in δ..s, u ^ (p - 1) * a u = C + ∫ u in M..s, u ^ (p - 1) * a u :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hconst_int : IntervalIntegrable (fun u => u ^ (p - 1) * (p * ε / 2)) volume M s := by
    refine ContinuousOn.intervalIntegrable ?_
    have hcont : ContinuousOn (fun u : ℝ => u ^ (p - 1)) (Set.uIcc M s) := by
      intro u hu
      rw [Set.uIcc_of_le hMs] at hu
      exact (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl (hMpos.trans_le hu.1).ne')).continuousWithinAt
    exact hcont.mul continuousOn_const
  have htail_le : ∫ u in M..s, u ^ (p - 1) * a u ≤ ∫ u in M..s, u ^ (p - 1) * (p * ε / 2) := by
    refine intervalIntegral.integral_mono_on hMs hi2 hconst_int ?_
    intro u hu
    exact mul_le_mul_of_nonneg_left (ha_small u hu.1)
      (Real.rpow_nonneg (hMpos.trans_le hu.1).le _)
  have htail_eval : ∫ u in M..s, u ^ (p - 1) * (p * ε / 2) =
      ((s ^ p - M ^ p) / p) * (p * ε / 2) := by
    rw [intervalIntegral.integral_mul_const]
    have hrpow : ∫ u in M..s, u ^ (p - 1) = (s ^ p - M ^ p) / p := by
      have h := integral_rpow (a := M) (b := s) (r := p - 1) (Or.inl (by linarith))
      simpa [sub_add_cancel] using h
    rw [hrpow]
  have hMp_nonneg : 0 ≤ M ^ p := Real.rpow_nonneg hMpos.le p
  have htail_bound : ∫ u in M..s, u ^ (p - 1) * a u ≤ (ε / 2) * s ^ p := by
    calc ∫ u in M..s, u ^ (p - 1) * a u
        ≤ ((s ^ p - M ^ p) / p) * (p * ε / 2) := htail_le.trans_eq htail_eval
      _ = (s ^ p - M ^ p) * (ε / 2) := by field_simp [hp.ne']
      _ ≤ s ^ p * (ε / 2) := by nlinarith
      _ = (ε / 2) * s ^ p := mul_comm _ _
  have htot_nonneg : 0 ≤ (1 / s ^ p) * ∫ u in δ..s, u ^ (p - 1) * a u := by
    refine mul_nonneg (by positivity) ?_
    refine intervalIntegral.integral_nonneg hδs ?_
    intro u hu
    exact mul_nonneg (Real.rpow_nonneg (hδ.trans hu.1) _) (ha_nonneg u hu.1)
  have htot_lt : (1 / s ^ p) * ∫ u in δ..s, u ^ (p - 1) * a u < ε := by
    rw [hsplit]
    calc (1 / s ^ p) * (C + ∫ u in M..s, u ^ (p - 1) * a u)
        ≤ (1 / s ^ p) * (C + (ε / 2) * s ^ p) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl htail_bound) (by positivity)
      _ = C / s ^ p + ε / 2 := by field_simp [hsppos.ne']
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htot_nonneg]
  exact htot_lt
