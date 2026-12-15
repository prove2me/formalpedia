-- Prove2me | solution 1 for Erdos488.exists_ratio_small
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:40:23.641046+00:00
-- url     : https://prove2.me/submissions/fe7b55f2-9351-4fda-bdce-cb760f0f1eb2

import Mathlib
import Definitions.hex_06.hex_4f.Def_E488_Smooth
import Theorems.hex_69.hex_e2.Thm_Erdos488_Psi_two_pow_le

section
open Finset Filter Topology

open scoped Classical

namespace Erdos488

lemma two_pow_mem_S (i : ℕ) : 2 ^ i ∈ S := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hpi
  rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hpi)]
  norm_num

lemma one_mem_S : 1 ∈ S := by simpa using two_pow_mem_S 0

lemma Psi_mono {x y : ℕ} (h : x ≤ y) : Psi x ≤ Psi y := by
  unfold Psi
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl h))

lemma one_le_Psi {x : ℕ} (hx : 1 ≤ x) : 1 ≤ Psi x := by
  unfold Psi
  exact card_pos.2 ⟨1, by simp [hx, one_mem_S]⟩

lemma Psi_67_pow_le (j : ℕ) : Psi (67 ^ j) ≤ (7 * j + 1) ^ (Nat.primesBelow 62).card := by
  calc Psi (67 ^ j) ≤ Psi (2 ^ (7 * j)) := Psi_mono (by
          rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) j)
    _ ≤ _ := Psi_two_pow_le _

end Erdos488
end

open Finset Filter Topology
open scoped Classical
open Erdos488
theorem solution (j₀ : ℕ) :
    ∃ j ≥ j₀, (Psi (67 ^ (j + 1)) : ℝ) ≤ 1.01 * Psi (67 ^ j) := by
  by_contra h
  push Not at h
  set π := (Nat.primesBelow 62).card
  -- exponential lower bound
  have hgrow : ∀ k : ℕ, (1.01 : ℝ) ^ k ≤ Psi (67 ^ (j₀ + k)) := by
    intro k
    induction k with
    | zero =>
      simpa using (Nat.one_le_cast.2 (one_le_Psi (Nat.one_le_pow _ _ (by norm_num))) : (1 : ℝ) ≤ _)
    | succ k ih =>
      have := h (j₀ + k) (by omega)
      rw [pow_succ, ← add_assoc]
      nlinarith
  -- polynomial upper bound, so (1.01)^k ≤ 8^π k^π for large k
  have hpoly : ∀ k : ℕ, 7 * j₀ + 1 ≤ k → (1.01 : ℝ) ^ k ≤ 8 ^ π * (k : ℝ) ^ π := by
    intro k hk
    have h1 := hgrow k
    have h2 : (Psi (67 ^ (j₀ + k)) : ℝ) ≤ ((7 * (j₀ + k) + 1 : ℕ) : ℝ) ^ π := by
      exact_mod_cast Psi_67_pow_le (j₀ + k)
    have h3 : ((7 * (j₀ + k) + 1 : ℕ) : ℝ) ≤ 8 * k := by
      have : 7 * (j₀ + k) + 1 ≤ 8 * k := by omega
      exact_mod_cast this
    calc (1.01 : ℝ) ^ k ≤ ((7 * (j₀ + k) + 1 : ℕ) : ℝ) ^ π := h1.trans h2
      _ ≤ (8 * k) ^ π := pow_le_pow_left₀ (by positivity) h3 _
      _ = 8 ^ π * (k : ℝ) ^ π := by rw [mul_pow]
  have ht := tendsto_pow_const_div_const_pow_of_one_lt π (by norm_num : (1 : ℝ) < 1.01)
  have hev := (tendsto_order.1 ht).2 (1 / 8 ^ π) (by positivity)
  obtain ⟨k, hk2, hk1⟩ := (hev.and (eventually_ge_atTop (7 * j₀ + 1))).exists
  have hp := hpoly k hk1
  have hpos : (0 : ℝ) < 1.01 ^ k := by positivity
  rw [div_lt_div_iff₀ hpos (by positivity)] at hk2
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8) π]
