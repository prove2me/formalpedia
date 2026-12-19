-- Prove2me | solution 1 for CarbonPricingTraffic.slowly_varying_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:15:26.127887+00:00
-- url     : https://prove2.me/submissions/0c941961-5cc9-472b-89c8-24e7f4cfc19e

import Mathlib

theorem solution (a α : ℕ → ℝ) (K S : ℝ) (ha : ∀ k, 0 ≤ a k) (hα : ∀ k, 0 ≤ α k)
    (hK : 0 < K) (hstep : ∀ k, |a (k + 1) - a k| ≤ K * α k)
    (hsum : ∀ n, ∑ k ∈ Finset.range n, α k * a k ≤ S)
    (hinf : ∀ ε > 0, ∀ n₀ : ℕ, ∃ k ≥ n₀, a k < ε) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  have hnn : ∀ k, 0 ≤ α k * a k := fun k => mul_nonneg (hα k) (ha k)
  have hsm : Summable (fun k => α k * a k) := summable_of_sum_range_le hnn hsum
  have hT := hsm.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hcon
  push Not at hcon
  -- choose N such that partial sums after N vary by less than δ
  set δ := ε * ε / (4 * K) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hT) (δ / 2) (by linarith)
  obtain ⟨k0, hk0N, hk0⟩ := hcon N
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha k0)] at hk0
  have hex : ∃ k, k0 ≤ k ∧ a k < ε / 2 := by
    obtain ⟨k, hk, hlt⟩ := hinf (ε / 2) (by linarith) k0
    exact ⟨k, hk, hlt⟩
  classical
  set k1 := Nat.find hex with hk1def
  have hk1 : k0 ≤ k1 ∧ a k1 < ε / 2 := Nat.find_spec hex
  have hmin : ∀ k, k0 ≤ k → k < k1 → ε / 2 ≤ a k := by
    intro k hk hlt
    have := Nat.find_min hex hlt
    push Not at this
    exact this hk
  have hk01 : k0 < k1 := by
    rcases lt_or_eq_of_le hk1.1 with h | h
    · exact h
    · exfalso; rw [← h] at hk1; linarith [hk1.2]
  -- telescoping: a k0 - a k1 ≤ K Σ_{[k0,k1)} α
  have htel : ∀ m, a k0 - a (k0 + m) ≤ K * ∑ k ∈ Finset.Ico k0 (k0 + m), α k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), mul_add]
      have := hstep (k0 + m)
      have := neg_abs_le (a (k0 + m + 1) - a (k0 + m))
      linarith
  obtain ⟨m, hm⟩ : ∃ m, k1 = k0 + m := ⟨k1 - k0, by omega⟩
  have h1 := htel m
  rw [← hm] at h1
  have hsumα : ε / 2 < K * ∑ k ∈ Finset.Ico k0 k1, α k := by linarith [hk1.2]
  -- weighted sum over the crossing is large
  have hw : ε / 2 * ∑ k ∈ Finset.Ico k0 k1, α k ≤ ∑ k ∈ Finset.Ico k0 k1, α k * a k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have := hmin k hk.1 hk.2
    nlinarith [hα k]
  have hbig : δ < ∑ k ∈ Finset.Ico k0 k1, α k * a k := by
    have : ε / 2 * (ε / (2 * K)) < ε / 2 * ∑ k ∈ Finset.Ico k0 k1, α k := by
      apply mul_lt_mul_of_pos_left _ (by linarith)
      rw [div_lt_iff₀ (by linarith)]; linarith
    have e : δ = ε / 2 * (ε / (2 * K)) := by rw [hδ]; field_simp; ring
    linarith
  -- but the partial sums are Cauchy
  have hd0 := hN k0 hk0N
  have hd1 := hN k1 (hk0N.trans hk1.1)
  rw [Real.dist_eq] at hd0 hd1
  have hsplit : ∑ k ∈ Finset.range k1, α k * a k =
      ∑ k ∈ Finset.range k0, α k * a k + ∑ k ∈ Finset.Ico k0 k1, α k * a k :=
    (Finset.sum_range_add_sum_Ico _ hk1.1).symm
  have := abs_sub_lt_iff.mp hd0
  have := abs_sub_lt_iff.mp hd1
  linarith
