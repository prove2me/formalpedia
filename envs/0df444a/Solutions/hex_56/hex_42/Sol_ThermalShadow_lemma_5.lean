-- Prove2me | solution 1 for ThermalShadow.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:23.088929+00:00
-- url     : https://prove2.me/submissions/312396f2-5294-4469-b5e5-7413b5f2b8a8

import Mathlib
import Definitions.hex_21.hex_e2.Def_ThermalShadow_BoolGibbs

open ThermalShadow

theorem solution (n : ℕ) (r β : ℝ) (f : (Fin n → Bool) → Bool)
    (hβ : Real.log 2 * n + r ≤ β) (hf : ∃ b, f b = false) :
    tvDist (boolGibbs β f) (boolGibbsInf f) ≤ Real.exp (-r) := by
  let S := Finset.univ.filter fun b => f b = false
  let T := Finset.univ.filter fun b => ¬ f b = false
  let Z := ∑ b, Real.exp (-β * bitVal (f b))
  have sum_levels (g : (Fin n → Bool) → ℝ) (x y : ℝ)
      (h0 : ∀ b, f b = false → g b = x) (h1 : ∀ b, f b = true → g b = y) :
      ∑ b, g b = S.card * x + T.card * y := by
    have hs : ∑ b ∈ S, g b = S.card • x :=
      Finset.sum_eq_card_nsmul fun b hb => h0 b (Finset.mem_filter.mp hb).2
    have ht : ∑ b ∈ T, g b = T.card • y := by
      apply Finset.sum_eq_card_nsmul
      intro b hb
      exact h1 b (by simpa using (Finset.mem_filter.mp hb).2)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => f b = false) g,
      hs, ht, nsmul_eq_mul, nsmul_eq_mul]
  have hZ : Z = S.card + T.card * Real.exp (-β) := by
    unfold Z
    rw [sum_levels _ 1 (Real.exp (-β)), mul_one]
    · intro b hb
      simp [hb, bitVal]
    · intro b hb
      simp [hb, bitVal]
  have hS : (1 : ℝ) ≤ S.card := by
    obtain ⟨b, hb⟩ := hf
    have h : 1 ≤ S.card := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
    exact_mod_cast h
  have hSZ : (S.card : ℝ) ≤ Z := by
    rw [hZ]
    exact le_add_of_nonneg_right (by positivity)
  have hSpos : (0 : ℝ) < S.card := lt_of_lt_of_le zero_lt_one hS
  have hZpos : 0 < Z := lt_of_lt_of_le hSpos hSZ
  have hT : (T.card : ℝ) ≤ 2 ^ n := by
    have h : T.card ≤ 2 ^ n := by
      simpa [Fintype.card_fun] using Finset.card_le_univ T
    exact_mod_cast h
  calc
    tvDist (boolGibbs β f) (boolGibbsInf f) =
        (S.card * (1 / (S.card : ℝ) - 1 / Z) + T.card * (Real.exp (-β) / Z)) / 2 := by
      unfold tvDist
      congr 1
      apply sum_levels
      · intro b hb
        simp only [boolGibbs, boolGibbsInf, hb, bitVal, Bool.false_eq_true, ↓reduceIte,
          mul_zero, Real.exp_zero]
        rw [abs_sub_comm]
        exact abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hSpos hSZ))
      · intro b hb
        simp only [boolGibbs, boolGibbsInf, hb, bitVal, Bool.true_eq_false, ↓reduceIte,
          mul_one, zero_div, sub_zero]
        exact abs_of_pos (div_pos (Real.exp_pos _) hZpos)
    _ = T.card * Real.exp (-β) / Z := by
      rw [mul_sub, ← mul_div_assoc, mul_one, div_self hSpos.ne',
        ← mul_div_assoc, mul_one, ← mul_div_assoc]
      field_simp
      linarith
    _ ≤ T.card * Real.exp (-β) := div_le_self (by positivity) (hS.trans hSZ)
    _ ≤ 2 ^ n * Real.exp (-β) := mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le
    _ = Real.exp (Real.log 2 * n + -β) := by
      rw [Real.exp_add, mul_comm (Real.log 2), Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    _ ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by linarith)
