-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.MemL.ey_single
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:40:42.909059+00:00
-- url     : https://prove2.me/submissions/74e689d9-a132-46e1-af0a-ffd829cbe1b4

import Mathlib
import Definitions.hex_9d.hex_15.Def_agt_games

set_option autoImplicit false

open Finset

theorem solution {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (u σ : S → ℝ)
    (hu : ∀ a, 0 ≤ u a ∧ u a ≤ 1) (hσ : AGT.IsLottery σ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hfix : ∀ a, |(σ a + max 0 (u a - ∑ c, σ c * u c)) /
        (1 + ∑ b, max 0 (u b - ∑ c, σ c * u c)) - σ a| < ε ^ 2 / (16 * (Fintype.card S : ℝ) ^ 3)) :
    ∀ a, u a ≤ ∑ c, σ c * u c + ε := by
  intro a
  by_contra hcon
  push Not at hcon
  set v : ℝ := ∑ c, σ c * u c with hv
  set g : S → ℝ := fun b => max 0 (u b - v) with hg
  set G : ℝ := ∑ b, g b with hG
  set K : ℝ := (Fintype.card S : ℝ) with hK
  set δ : ℝ := ε ^ 2 / (16 * K ^ 3) with hδ
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hK]; exact_mod_cast Fintype.card_pos
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun c _ => mul_nonneg (hσ.1 c) (hu c).1
  have hv1 : v ≤ 1 := by
    calc v ≤ ∑ c, σ c * 1 := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hu c).2 (hσ.1 c)
      _ = 1 := by simp [hσ.2]
  have hg0 : ∀ b, 0 ≤ g b := fun b => le_max_left _ _
  have hg1 : ∀ b, g b ≤ 1 := fun b => max_le (by norm_num) (by linarith [(hu b).2])
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun b _ => hg0 b
  have hGK : G ≤ K := by
    calc G ≤ ∑ _b : S, (1 : ℝ) := Finset.sum_le_sum fun b _ => hg1 b
      _ = K := by simp [hK]
  have hsq : ∀ b, (u b - v) * g b = g b ^ 2 := by
    intro b
    simp only [hg]
    rcases le_total 0 (u b - v) with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  have hzero : ∑ b, (u b - v) * σ b = 0 := by
    have : ∑ b, (u b - v) * σ b = ∑ b, σ b * u b - v * ∑ b, σ b := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, hσ.2]; simp [hv]
  have hid : ∑ b, g b ^ 2 = ∑ b, (u b - v) * (g b - σ b * G) := by
    have : ∑ b, (u b - v) * (g b - σ b * G) = ∑ b, (u b - v) * g b - G * ∑ b, (u b - v) * σ b := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [this, hzero, mul_zero, sub_zero]
    exact Finset.sum_congr rfl fun b _ => (hsq b).symm
  have hpt : ∀ b, (u b - v) * (g b - σ b * G) ≤ (1 + K) * δ := by
    intro b
    have hpos : 0 < 1 + G := by linarith
    have he : g b - σ b * G = (1 + G) * ((σ b + g b) / (1 + G) - σ b) := by
      field_simp; ring
    have hfb := hfix b
    have hfb' : |(σ b + g b) / (1 + G) - σ b| < δ := hfb
    have hub : |u b - v| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(hu b).1, (hu b).2]
    calc (u b - v) * (g b - σ b * G) ≤ |(u b - v) * (g b - σ b * G)| := le_abs_self _
      _ = |u b - v| * ((1 + G) * |(σ b + g b) / (1 + G) - σ b|) := by
          rw [abs_mul, he, abs_mul, abs_of_pos hpos]
      _ ≤ 1 * ((1 + K) * δ) := by
          apply mul_le_mul hub _ (by positivity) (by norm_num)
          apply mul_le_mul (by linarith) hfb'.le (abs_nonneg _) (by linarith)
      _ = (1 + K) * δ := one_mul _
  have hsum : ∑ b, g b ^ 2 ≤ K * ((1 + K) * δ) := by
    rw [hid]
    calc ∑ b, (u b - v) * (g b - σ b * G) ≤ ∑ _b : S, (1 + K) * δ := Finset.sum_le_sum fun b _ => hpt b
      _ = K * ((1 + K) * δ) := by simp [hK]
  have hga : ε < g a := lt_of_lt_of_le (by linarith) (le_max_right 0 (u a - v))
  have hga2 : ε ^ 2 < g a ^ 2 := by nlinarith
  have hsingle : g a ^ 2 ≤ ∑ b, g b ^ 2 :=
    Finset.single_le_sum (f := fun b => g b ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  have hbound : K * ((1 + K) * δ) ≤ ε ^ 2 / 8 := by
    rw [hδ]
    have hK0 : 0 < K := by linarith
    rw [div_eq_mul_inv]
    have : K * ((1 + K) * (ε ^ 2 * (16 * K ^ 3)⁻¹)) = ε ^ 2 * ((1 + K) / (16 * K ^ 2)) := by
      field_simp
    rw [this]
    have h2 : (1 + K) / (16 * K ^ 2) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    nlinarith [sq_nonneg ε]
  nlinarith [sq_nonneg ε]
