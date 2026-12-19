-- Prove2me | solution 1 for partition_parity_parkin_shanks_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:55:34.913657+00:00
-- url     : https://prove2.me/submissions/8cdc0d3b-d473-4fd7-9b42-eb772940edc0

import Mathlib

open Filter
open scoped Classical Topology

theorem solution
    (hp : ∀ n : ℕ, 0 < n → (Fintype.card (Nat.Partition n) : ZMod 2) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        if n - 2 * k ∈ Set.range pentagonal then (Fintype.card (Nat.Partition k) : ZMod 2) else 0)
    (h2 : ∃ a : ℕ → ZMod 2, a 0 = 1 ∧
      (∀ n : ℕ, 0 < n → a n =
        ∑ k ∈ Finset.range (n / 2 + 1),
          if n - 2 * k ∈ Set.range pentagonal then a k else 0) ∧
      Tendsto (fun b : ℕ => (({n : ℕ | a n = 1} ∩ Set.Iio b).ncard : ℝ) / ((Set.Iio b).ncard : ℝ))
        atTop (𝓝 (1 / 2))) :
    Tendsto (fun b : ℕ => (({n : ℕ | Even (Fintype.card (Nat.Partition n))} ∩ Set.Iio b).ncard : ℝ) / ((Set.Iio b).ncard : ℝ))
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun b : ℕ => (({n : ℕ | Odd (Fintype.card (Nat.Partition n))} ∩ Set.Iio b).ncard : ℝ) / ((Set.Iio b).ncard : ℝ))
      atTop (𝓝 (1 / 2)) := by
  obtain ⟨a, ha0, ha, hd⟩ := h2
  have p0 : Fintype.card (Nat.Partition 0) = 1 := by decide
  have heq (n : ℕ) : a n = (Fintype.card (Nat.Partition n) : ZMod 2) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · simp [hn, ha0, p0]
      rw [ha n (by omega), hp n (by omega)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn := Finset.mem_range.mp hk
      rw [ih k (by omega)]
  have hodd : Tendsto (fun b : ℕ => (({n : ℕ | Odd (Fintype.card (Nat.Partition n))} ∩ Set.Iio b).ncard : ℝ) / ((Set.Iio b).ncard : ℝ))
      atTop (𝓝 (1 / 2)) := by
    simpa only [heq, ZMod.natCast_eq_one_iff_odd] using hd
  refine ⟨?_, hodd⟩
  have hu : Tendsto (fun b : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hsub := hu.sub hodd
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  have hc : (({n : ℕ | Even (Fintype.card (Nat.Partition n))} ∩ Set.Iio b).ncard) +
      (({n : ℕ | Odd (Fintype.card (Nat.Partition n))} ∩ Set.Iio b).ncard) = (Set.Iio b).ncard := by
    have he : {n : ℕ | Even (Fintype.card (Nat.Partition n))} ∩ Set.Iio b =
        Set.Iio b \ ({n : ℕ | Odd (Fintype.card (Nat.Partition n))} ∩ Set.Iio b) := by
      ext i
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_sdiff, Nat.not_odd_iff_even.symm]
      tauto
    rw [he]
    exact Set.ncard_sdiff_add_ncard_of_subset Set.inter_subset_right (Set.finite_Iio b)
  have hne : ((Set.Iio b).ncard : ℝ) ≠ 0 := by
    have : (Set.Iio b).ncard = b := by
      rw [show (Set.Iio b : Set ℕ) = (Finset.range b : Set ℕ) by ext x; simp]
      rw [Set.ncard_coe_finset, Finset.card_range]
    rw [this]; positivity
  have h1 : (1 : ℝ) = ((Set.Iio b).ncard : ℝ) / ((Set.Iio b).ncard : ℝ) := (div_self hne).symm
  rw [h1, ← sub_div]
  congr 1
  exact sub_eq_of_eq_add (by exact_mod_cast hc.symm)
