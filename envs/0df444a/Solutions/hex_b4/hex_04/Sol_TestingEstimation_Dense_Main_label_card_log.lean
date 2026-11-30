-- Prove2me | solution 1 for TestingEstimation.Dense.Main.label_card_log
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:11:50.482394+00:00
-- url     : https://prove2.me/submissions/92cb1ed1-cd0d-4c53-9506-0ec89b491783

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

noncomputable section
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

namespace G5L

theorem card_edge_le (a : ℕ) : Fintype.card (Edge a) ≤ a ^ 2 := by
  calc Fintype.card (Edge a) ≤ Fintype.card (Fin a × Fin a) := Fintype.card_subtype_le _
    _ = a ^ 2 := by simp [sq]

theorem card_sc_le (a : ℕ) :
    Fintype.card (Symbol a × Color a) ≤ 2 ^ (3 * (a + 2) ^ 2) := by
  have hE := card_edge_le a
  have hS : Fintype.card (TestingEstimation.Dense.Symbol a) ≤ 2 ^ (a ^ 2 + 3) := by
    have hS0 : Fintype.card (TestingEstimation.Dense.Symbol a) =
        1 + (2 + 2 * 2 ^ Fintype.card (Edge a)) := by
      simp [TestingEstimation.Dense.Symbol, TestingEstimation.Dense.Graph]
    rw [hS0]
    have h1 : 2 ^ Fintype.card (Edge a) ≤ 2 ^ (a ^ 2) := Nat.pow_le_pow_right (by norm_num) hE
    have h2 : 1 ≤ 2 ^ (a ^ 2) := Nat.one_le_two_pow
    have : 2 ^ (a ^ 2 + 3) = 8 * 2 ^ (a ^ 2) := by ring
    omega
  have hC : Fintype.card (Color a) ≤ 2 ^ (2 * a + 1) := by
    simp only [Color, Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    have : 2 ^ (2 * a + 1) = 2 * (2 ^ a * 2 ^ a) := by ring
    nlinarith
  rw [Fintype.card_prod]
  calc Fintype.card (Symbol a) * Fintype.card (Color a) ≤ 2 ^ (a ^ 2 + 3) * 2 ^ (2 * a + 1) :=
        Nat.mul_le_mul hS hC
    _ = 2 ^ (a ^ 2 + 3 + (2 * a + 1)) := by rw [← pow_add]
    _ ≤ 2 ^ (3 * (a + 2) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem logTwo_pow_two (k : ℕ) : logTwo ((2:ℝ) ^ k) = k := by
  unfold logTwo
  rw [Real.log_pow]
  have : Real.log 2 ≠ 0 := by positivity
  field_simp

theorem logTwo_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : logTwo x ≤ logTwo y := by
  unfold logTwo
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos (by norm_num)).le

theorem logTwo_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ logTwo x := by
  unfold logTwo
  exact div_nonneg (Real.log_nonneg hx) (Real.log_pos (by norm_num)).le

end G5L

open G5L

theorem solution (a : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    logTwo (Fintype.card (Label a γ) : ℝ) ≤ ((γ^2)⁻¹ + 1) * (3 * ((a+2 : ℕ) : ℝ)^2) := by
  set B := Fintype.card (Symbol a × Color a) with hB
  set L := ⌈(γ^2)⁻¹⌉₊ with hL
  have hcard : Fintype.card (Label a γ) = B ^ L := by
    simp only [Label, Fintype.card_fun, Fintype.card_fin, hB, hL]
  have hBpos : 1 ≤ B := Fintype.card_pos
  have hlog : logTwo ((B ^ L : ℕ) : ℝ) = L * logTwo (B : ℝ) := by
    unfold logTwo; push_cast; rw [Real.log_pow]; ring
  rw [hcard, hlog]
  have hLb : (L : ℝ) ≤ (γ^2)⁻¹ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hBb : logTwo (B : ℝ) ≤ 3 * ((a+2 : ℕ) : ℝ)^2 := by
    have h1 : (B : ℝ) ≤ (2:ℝ) ^ (3 * (a + 2) ^ 2) := by exact_mod_cast card_sc_le a
    calc logTwo (B : ℝ) ≤ logTwo ((2:ℝ) ^ (3 * (a + 2) ^ 2)) :=
          logTwo_mono (by exact_mod_cast hBpos) h1
      _ = 3 * ((a+2 : ℕ) : ℝ)^2 := by rw [logTwo_pow_two]; push_cast; ring
  have h0 : 0 ≤ logTwo (B : ℝ) := logTwo_nonneg (by exact_mod_cast hBpos)
  exact mul_le_mul hLb hBb h0 (by positivity)
