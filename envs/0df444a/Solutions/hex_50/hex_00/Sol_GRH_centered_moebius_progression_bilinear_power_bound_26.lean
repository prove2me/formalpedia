-- Prove2me | solution 26 for GRH.centered_moebius_progression_bilinear_power_bound
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T02:25:28.66078+00:00
-- url     : https://prove2.me/submissions/9ed1735f-62ef-4fa7-8e3a-3ca17f3403e5

import Theorems.hex_01.hex_ba.Thm_GRH_centered_moebius_bound_iff_lower_bound_at_squares
import Theorems.hex_ca.hex_a2.Thm_GRH_centered_moebius_square_block_control
import Theorems.hex_b1.hex_b4.Thm_GRH_signed_square_block_moebius_means_below_boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset

private theorem square_lower (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a)
    (σ : ℝ) (hhalf : 1 / 2 < σ) (hone : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℕ,
      -(C * ((u : ℝ) ^ 2 + 1) ^ σ) ≤ GRH.centeredMoebiusBilinear q a (u ^ 2) := by
  obtain ⟨⟨K, hK, hclose⟩, habove⟩ := GRH.centered_moebius_square_block_control q a ha
  by_cases hbound : σ ≤ (0.8749570698 : ℝ)
  · obtain ⟨C, hC, hmean⟩ :=
      GRH.signed_square_block_moebius_means_below_boundary q a ha σ hhalf hbound
    refine ⟨C + 2 * K, add_nonneg hC (mul_nonneg (by norm_num) hK), ?_⟩
    intro u
    have square_root : (u ^ 2).sqrt = u := Nat.sqrt_eq' u
    have h := hclose (u ^ 2)
    dsimp only at h
    rw [square_root] at h
    let X := ((u : ℝ) ^ 2 + 1) ^ σ
    have one_le_X : (1 : ℝ) ≤ X := by
      apply Real.one_le_rpow (by nlinarith [sq_nonneg (u : ℝ)]) (by linarith)
    have u_le_X : (u : ℝ) ≤ X := by
      calc
        _ ≤ Real.sqrt ((u : ℝ) ^ 2 + 1) :=
          (Real.le_sqrt (Nat.cast_nonneg u) (by positivity)).mpr (by linarith)
        _ ≤ X := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (u : ℝ)]) hhalf.le
    have shift : K * ((u : ℝ) + 1) ≤ K * (2 * X) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    change -((C + 2 * K) * X) ≤ _
    nlinarith only [(abs_le.mp h).1, (abs_le.mp (hmean u)).1, shift]
  · obtain ⟨C, hC, hpoint⟩ := habove σ (lt_of_not_ge hbound) hone
    refine ⟨C, hC, fun u => ?_⟩
    have h := (abs_le.mp (hpoint (u * u))).1
    rw [Nat.cast_mul] at h
    simpa only [pow_two] using h

theorem solution
    (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (σ : ℝ)
    (hhalf : (1 / 2 : ℝ) < σ) (hone : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |GRH.centeredMoebiusBilinear q a N| ≤ C * ((N : ℝ) + 1) ^ σ := by
  exact GRH.centered_moebius_bound_iff_lower_bound_at_squares.mpr
    square_lower q a ha σ hhalf hone
