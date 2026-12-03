-- Prove2me | solution 1 for MarkovIdentityTest.Reversible.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:33:45.767826+00:00
-- url     : https://prove2.me/submissions/62025e74-8ae5-445b-861a-4ae069ab7260

import Mathlib
import Definitions.hex_dd.hex_82.Def_MarkovIdentityTest_Reversible_Discrepancy
import Definitions.hex_a7.hex_02.Def_MarkovIdentityTest_Reversible_RowStatistics

open MarkovIdentityTest.Reversible

lemma markovid_term (p q τ v : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hτ : 0 ≤ τ) (hpτ : 0 < p + τ)
    (hv : (v = 1 / (p + τ) ∧ (q = 0 ∨ 1 / (p + τ) * q ≤ 3)) ∨
      (0 < q ∧ v = 3 / q ∧ 3 / q < 1 / (p + τ))) :
    0 ≤ v * q ^ 2 + 1 / (p + τ) * p ^ 2 - 2 * (1 / (p + τ)) * p * q ∧
    v * q ^ 2 + 1 / (p + τ) * p ^ 2 - 2 * (1 / (p + τ)) * p * q ≤ 3 * q + p ∧
    q * (v * q - 1 / (p + τ) * p) ^ 2 ≤
      4 * (v * q ^ 2 + 1 / (p + τ) * p ^ 2 - 2 * (1 / (p + τ)) * p * q) ∧
    (Real.sqrt p - Real.sqrt q) ^ 2 - τ ≤
      v * q ^ 2 + 1 / (p + τ) * p ^ 2 - 2 * (1 / (p + τ)) * p * q := by
  set w := 1 / (p + τ) with hw_def
  have hw0 : 0 < w := by positivity
  have hw1 : w * (p + τ) = 1 := by rw [hw_def]; field_simp
  have hx : w * p ≤ 1 := by nlinarith
  have hx0 : 0 ≤ w * p := by positivity
  set a := Real.sqrt p with ha_def
  set b := Real.sqrt q with hb_def
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have haa : a ^ 2 = p := Real.sq_sqrt hp
  have hbb : b ^ 2 = q := Real.sq_sqrt hq
  rcases hv with ⟨rfl, hwq⟩ | ⟨hq0, rfl, hlt⟩
  · have hwq' : w * q ≤ 3 := by
      rcases hwq with h | h
      · rw [h]; norm_num
      · exact h
    have hTv : w * q ^ 2 + w * p ^ 2 - 2 * w * p * q = w * (q - p) ^ 2 := by ring
    rw [hTv]
    have hT0 : 0 ≤ w * (q - p) ^ 2 := by positivity
    refine ⟨hT0, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg hw0.le (mul_nonneg hp hq), mul_le_mul_of_nonneg_left hwq' hq,
        mul_le_mul_of_nonneg_left hx hp]
    · have : q * (w * q - w * p) ^ 2 = (w * q) * (w * (q - p) ^ 2) := by ring
      rw [this]; nlinarith [mul_le_mul_of_nonneg_right hwq' hT0]
    · -- s = (a-b)^2, A = (a+b)^2, T = w s A
      have hTsA : w * (q - p) ^ 2 = w * ((a - b) ^ 2 * (a + b) ^ 2) := by
        rw [← haa, ← hbb]; ring
      rw [hTsA]
      have hs0 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
      have hsA : (a - b) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [mul_nonneg ha0 hb0]
      have hAp : p ≤ (a + b) ^ 2 := by nlinarith [mul_nonneg ha0 hb0]
      have key : (a - b) ^ 2 * (p + τ) - τ * (p + τ) ≤ (a - b) ^ 2 * (a + b) ^ 2 := by
        rcases le_total (p + τ) ((a + b) ^ 2) with h | h
        · nlinarith [mul_le_mul_of_nonneg_left h hs0, mul_nonneg hτ hpτ.le]
        · nlinarith [mul_le_mul (hsA.trans h) (show p + τ - (a + b) ^ 2 ≤ τ by linarith)
            (by linarith) hpτ.le]
      have : (a - b) ^ 2 - τ = w * ((a - b) ^ 2 * (p + τ) - τ * (p + τ)) := by
        rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_comm w ((a - b) ^ 2), mul_assoc, hw1,
          mul_comm w τ, mul_assoc, hw1]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left key hw0.le
  · have h3q : 3 / q * q = 3 := by field_simp
    have hT : 3 / q * q ^ 2 + w * p ^ 2 - 2 * w * p * q = q * (3 - 2 * (w * p)) + (w * p) * p := by
      have : 3 / q * q ^ 2 = 3 * q := by field_simp
      rw [this]; ring
    rw [hT]
    have hTq : q ≤ q * (3 - 2 * (w * p)) + (w * p) * p := by
      nlinarith [mul_le_mul_of_nonneg_left hx hq, mul_nonneg hx0 hp]
    refine ⟨by linarith, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg hx0 hq, mul_le_mul_of_nonneg_left hx hp]
    · have : 3 / q * q - w * p = 3 - w * p := by rw [h3q]
      rw [this]
      nlinarith [mul_nonneg hq (mul_nonneg (sub_nonneg.2 hx) (show (0:ℝ) ≤ w * p + 3 by linarith)),
        mul_nonneg hx0 hp]
    · -- 3(p+τ) < q so p < q, (a-b)^2 ≤ q
      have hpq : 3 * (p + τ) < q := by
        rw [div_lt_div_iff₀ hq0 hpτ] at hlt; linarith
      have hab : a ≤ b := by
        rw [ha_def, hb_def]; exact Real.sqrt_le_sqrt (by linarith)
      nlinarith [mul_nonneg ha0 (sub_nonneg.2 hab)]

theorem solution (d : ℕ) (p q : Fin d → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hp1 : ∑ j, p j = 1) (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (τ : ℝ) (hτ : 0 ≤ τ) (hpτ : ∀ j, 0 < p j + τ) :
    0 ≤ rowSignal (tauWeight τ p) p q ∧ rowSignal (tauWeight τ p) p q ≤ 4 ∧
      ∑ j, q j * clipCoeff (tauWeight τ p) p q j ^ 2 ≤ 4 * rowSignal (tauWeight τ p) p q ∧
      2 * hellingerSq p q - d * τ ≤ rowSignal (tauWeight τ p) p q := by
  have H : ∀ j, _ := fun j => markovid_term (p j) (q j) τ (cappedWeight (tauWeight τ p) q j)
    (hp j) (hq j) hτ (hpτ j) (by
      unfold cappedWeight tauWeight
      by_cases h0 : q j = 0
      · left; simp [h0]
      · simp only [h0, if_false]
        rcases le_or_gt (1 / (p j + τ)) (3 / q j) with h | h
        · left
          refine ⟨min_eq_left h, Or.inr ?_⟩
          have hq0 : 0 < q j := lt_of_le_of_ne (hq j) (Ne.symm h0)
          calc 1 / (p j + τ) * q j ≤ 3 / q j * q j := mul_le_mul_of_nonneg_right h hq0.le
            _ = 3 := by field_simp
        · right
          exact ⟨lt_of_le_of_ne (hq j) (Ne.symm h0), min_eq_right h.le, h⟩)
  have hF : rowSignal (tauWeight τ p) p q = ∑ j, (cappedWeight (tauWeight τ p) q j * q j ^ 2
      + 1 / (p j + τ) * p j ^ 2 - 2 * (1 / (p j + τ)) * p j * q j) := by
    unfold rowSignal tauWeight; rfl
  have hK : ∑ j, q j * clipCoeff (tauWeight τ p) p q j ^ 2 =
      ∑ j, q j * (cappedWeight (tauWeight τ p) q j * q j - 1 / (p j + τ) * p j) ^ 2 := by
    unfold clipCoeff tauWeight; rfl
  have hH : 2 * hellingerSq p q - d * τ = ∑ j, ((Real.sqrt (p j) - Real.sqrt (q j)) ^ 2 - τ) := by
    unfold hellingerSq
    have : ∀ j, (Real.sqrt (p j) - Real.sqrt (q j)) ^ 2 - τ
        = p j + q j - 2 * Real.sqrt (p j * q j) - τ := by
      intro j
      rw [Real.sqrt_mul (hp j)]
      nlinarith [Real.sq_sqrt (hp j), Real.sq_sqrt (hq j)]
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hq1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hF, hK, hH]
  refine ⟨Finset.sum_nonneg fun j _ => (H j).1, ?_, ?_, ?_⟩
  · calc _ ≤ ∑ j, (3 * q j + p j) := Finset.sum_le_sum fun j _ => (H j).2.1
      _ = 4 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hp1, hq1]; norm_num
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (H j).2.2.1
  · exact Finset.sum_le_sum fun j _ => (H j).2.2.2
