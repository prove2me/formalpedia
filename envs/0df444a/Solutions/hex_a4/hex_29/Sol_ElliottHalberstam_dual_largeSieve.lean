-- Prove2me | solution 1 for ElliottHalberstam.dual_largeSieve
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:21:06.17624+00:00
-- url     : https://prove2.me/submissions/489b1b05-eb25-4b25-b837-fa31d3c15244

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Theorems.hex_37.hex_ac.Thm_ElliottHalberstam_window_le
import Theorems.hex_65.hex_3e.Thm_ElliottHalberstam_dual_square_le

open Finset
open ElliottHalberstam
variable {ι : Type*}
variable [DecidableEq ι]
theorem solution (α : ι → ℝ) (s : Finset ι) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ distInt (α r - α r')) (b : ι → ℂ) (c : ℝ)
    (N : ℕ) :
    ∑ n ∈ range N, ‖∑ r ∈ s, b r * eC ((c + n) * α r)‖ ^ 2 ≤
      (4 * N + 5 / δ + 4) * ∑ r ∈ s, ‖b r‖ ^ 2 := by
  set H : ℕ := max N ⌈1 / δ⌉₊ with hH
  have hHN : N ≤ H := le_max_left _ _
  have hHδ : 1 / δ ≤ H := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right N ⌈1 / δ⌉₊)
  have hδinv : 0 < 1 / δ := by positivity
  have hH0 : (0 : ℝ) < H := lt_of_lt_of_le hδinv hHδ
  have hHle : (H : ℝ) ≤ N + 1 / δ + 1 := by
    have h1 : (⌈1 / δ⌉₊ : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one hδinv.le
    have h2 : (H : ℝ) = max (N : ℝ) (⌈1 / δ⌉₊ : ℝ) := by rw [hH]; push_cast; rfl
    rw [h2]
    exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  set B : ℝ := ∑ r ∈ s, ‖b r‖ ^ 2 with hB
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ ↦ by positivity
  set g : ℕ → ℝ := fun t ↦ ‖∑ r ∈ s, b r * eC ((c - H + t) * α r)‖ ^ 2 with hg
  have hsq := dual_square_le α s hδ hsep b (c - H) (2 * H)
  have hwin := window_le g (fun _ ↦ by positivity) H
  have hgsq : ∑ k ∈ range (2 * H), ∑ l ∈ range (2 * H), g (k + l) ≤
      (((2 * H : ℕ) : ℝ) ^ 2 + 1 / δ ^ 2) * B := by
    refine le_of_eq_of_le ?_ hsq
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
    simp only [hg]
    congr 4
    push_cast; ring_nf
  have hN : ∑ n ∈ range N, ‖∑ r ∈ s, b r * eC ((c + n) * α r)‖ ^ 2 ≤
      ∑ t ∈ Ico H (2 * H), g t := by
    rw [sum_Ico_eq_sum_range]
    have e : 2 * H - H = H := by omega
    rw [e]
    calc ∑ n ∈ range N, ‖∑ r ∈ s, b r * eC ((c + n) * α r)‖ ^ 2
        = ∑ n ∈ range N, g (H + n) := by
          refine sum_congr rfl fun n _ ↦ ?_
          simp only [hg]
          congr 4
          push_cast; ring_nf
      _ ≤ ∑ n ∈ range H, g (H + n) :=
          sum_le_sum_of_subset_of_nonneg (range_mono hHN) fun _ _ _ ↦ by positivity
  have hmain : (H : ℝ) * ∑ t ∈ Ico H (2 * H), g t ≤ (((2 * H : ℕ) : ℝ) ^ 2 + 1 / δ ^ 2) * B :=
    hwin.trans hgsq
  have hfin : ∑ t ∈ Ico H (2 * H), g t ≤ (4 * H + 1 / (H * δ ^ 2)) * B := by
    rw [← mul_le_mul_iff_of_pos_left hH0]
    refine hmain.trans (le_of_eq ?_)
    push_cast
    field_simp
    ring
  have hconst : 4 * (H : ℝ) + 1 / (H * δ ^ 2) ≤ 4 * N + 5 / δ + 4 := by
    have h1 : 1 / ((H : ℝ) * δ ^ 2) ≤ 1 / δ := by
      rw [div_le_div_iff₀ (by positivity) hδ]
      have : 1 ≤ (H : ℝ) * δ := by
        have := (div_le_iff₀ hδ).1 hHδ
        linarith
      nlinarith
    have h2 : 4 * (1 / δ) + 1 / δ = 5 / δ := by ring
    linarith
  calc ∑ n ∈ range N, ‖∑ r ∈ s, b r * eC ((c + n) * α r)‖ ^ 2
      ≤ ∑ t ∈ Ico H (2 * H), g t := hN
    _ ≤ (4 * H + 1 / (H * δ ^ 2)) * B := hfin
    _ ≤ (4 * N + 5 / δ + 4) * B := mul_le_mul_of_nonneg_right hconst hB0
