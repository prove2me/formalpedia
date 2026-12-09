-- Prove2me | solution 1 for Helfgott.sum_geom_windows_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T09:53:26.519766+00:00
-- url     : https://prove2.me/submissions/31f4facc-b354-4883-9308-53f58639c06b

import Mathlib
open scoped Real

theorem solution {S : Finset ℂ} (m : ℂ → ℝ) (_hm : ∀ u ∈ S, 0 ≤ m u) (idx : ℂ → ℕ)
    {Z0 c E ρ : ℝ} (hZ0 : 0 ≤ Z0) (hc : 0 ≤ c) (hE : 0 ≤ E) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hZ : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => idx u = k), m u ≤ Z0 + c * (k + 1)) :
    ∑ u ∈ S, m u * (E * ρ ^ idx u) ≤ E * (Z0 / (1 - ρ) + c / (1 - ρ) ^ 2) := by
  set K := (S.image idx).sup id + 1 with hK
  have hmaps : ∀ u ∈ S, idx u ∈ Finset.range K := by
    intro u hu
    rw [Finset.mem_range, hK, Nat.lt_succ_iff]
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem idx hu)
  have h1 : ∑ u ∈ S, m u * (E * ρ ^ idx u) =
      ∑ k ∈ Finset.range K, E * ρ ^ k * ∑ u ∈ S.filter (fun u => idx u = k), m u := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [(Finset.mem_filter.1 hu).2]; ring
  rw [h1]
  have hρn : ‖ρ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hρ0]; exact hρ1
  have hs1 := summable_geometric_of_lt_one hρ0 hρ1
  have hs2 : Summable fun n : ℕ => (n : ℝ) * ρ ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hρn
  have hg1 : ∑ k ∈ Finset.range K, ρ ^ k ≤ 1 / (1 - ρ) := by
    rw [one_div, ← tsum_geometric_of_lt_one hρ0 hρ1]
    exact hs1.sum_le_tsum _ fun k _ => by positivity
  have hg2 : ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * ρ ^ k ≤ 1 / (1 - ρ) ^ 2 := by
    have hsum : Summable fun n : ℕ => ((n : ℝ) + 1) * ρ ^ n := by
      simpa [add_mul] using hs2.add hs1
    have ht : ∑' n : ℕ, ((n : ℝ) + 1) * ρ ^ n = 1 / (1 - ρ) ^ 2 := by
      simp_rw [add_mul, one_mul]
      rw [hs2.tsum_add hs1, (hasSum_coe_mul_geometric_of_norm_lt_one hρn).tsum_eq,
        tsum_geometric_of_lt_one hρ0 hρ1]
      have : (1 - ρ) ≠ 0 := by linarith
      field_simp; ring
    rw [← ht]
    exact hsum.sum_le_tsum _ fun k _ => by positivity
  calc ∑ k ∈ Finset.range K, E * ρ ^ k * ∑ u ∈ S.filter (fun u => idx u = k), m u
      ≤ ∑ k ∈ Finset.range K, E * ρ ^ k * (Z0 + c * (k + 1)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hZ k) (by positivity)
    _ = E * (Z0 * ∑ k ∈ Finset.range K, ρ ^ k + c * ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * ρ ^ k) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ E * (Z0 * (1 / (1 - ρ)) + c * (1 / (1 - ρ) ^ 2)) := by gcongr
    _ = _ := by ring
