-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_margin_bound_parameter_choice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:18:40.500046+00:00
-- url     : https://prove2.me/submissions/531ebdce-f1e4-4ebc-9a25-4f2082216b18

import Mathlib

open Real

theorem solution (ℓ d m : ℕ) (hℓ : 2 ≤ ℓ) (hd : 1 ≤ d) (hdm : d ≤ ℓ * m)
    (θ δ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let ε : ℝ := 16 * Real.sqrt (Real.log (16 * Real.log ℓ / (δ * θ ^ 2)) / (8 * m) +
        2 * d / (m * θ ^ 2) * Real.log (2 * Real.exp 1 * ℓ * m / d) *
          Real.log (Real.exp 1 * ℓ ^ 2 * m / d))
    16 * Real.sqrt (d / (m * Real.exp 1)) ≤ ε ∧
      16 * Real.log ℓ / θ ^ 2 *
          (2 * Real.exp 1 * ℓ * m / d) ^ (32 * d / θ ^ 2 * Real.log (16 * ℓ / ε)) *
          Real.exp (-(m * ε ^ 2) / 32) ≤ δ := by
  intro ε
  have hℓr : (2:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hdr : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hdm; omega
    · exact h
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hdmr : (d:ℝ) ≤ ℓ * m := by exact_mod_cast hdm
  have he1 : (1:ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) one_ne_zero; linarith
  have he2 : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9; linarith
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlogℓ : 0 < Real.log ℓ := Real.log_pos (by linarith)
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hθ2le : θ ^ 2 ≤ 1 := by nlinarith
  set A : ℝ := 16 * Real.log ℓ / θ ^ 2 with hA
  clear_value A
  have hApos : 0 < A := by rw [hA]; positivity
  -- log 2 > 1/2 so A ≥ 8 > 1
  have hlog2 : (1:ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlogℓ2 : Real.log 2 ≤ Real.log ℓ := Real.log_le_log (by norm_num) hℓr
  have hA8 : 8 ≤ A := by
    rw [hA, le_div_iff₀ hθ2]; nlinarith
  set B : ℝ := 2 * Real.exp 1 * ℓ * m / d with hB
  set C : ℝ := Real.exp 1 * ℓ ^ 2 * m / d with hC
  clear_value B C
  have hdpos : (0:ℝ) < d := by linarith
  have hBge : 2 * Real.exp 1 ≤ B := by
    rw [hB, le_div_iff₀ hdpos]
    have : 0 < 2 * Real.exp 1 := by positivity
    nlinarith
  have hCge : Real.exp 1 * ℓ ≤ C := by
    rw [hC, le_div_iff₀ hdpos]
    have h1 : Real.exp 1 * ℓ * d ≤ Real.exp 1 * ℓ * (ℓ * m) := by
      apply mul_le_mul_of_nonneg_left hdmr; positivity
    nlinarith
  set L1 := Real.log B with hL1d
  set L2 := Real.log C with hL2d
  clear_value L1 L2
  have hL1 : 1 ≤ L1 := by
    rw [hL1d, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1); linarith
  have hL2 : 1 ≤ L2 := by
    rw [hL2d, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1); nlinarith
  set q1 : ℝ := Real.log (A / δ) / (8 * m) with hq1
  set q2 : ℝ := 2 * d / (m * θ ^ 2) * L1 * L2 with hq2
  clear_value q1 q2
  have hAδ : 1 ≤ A / δ := by rw [le_div_iff₀ hδ]; linarith
  have hq1nn : 0 ≤ q1 := by
    rw [hq1]; apply div_nonneg (Real.log_nonneg hAδ); positivity
  have hεdef : ε = 16 * Real.sqrt (q1 + q2) := by
    simp only [ε]
    rw [hq1, hq2, hA, hL1d, hL2d, hB, hC, div_div, mul_comm (θ ^ 2) δ]
  clear_value ε
  have hq2ge : d / (m * Real.exp 1) ≤ q2 := by
    have hL12 : 1 ≤ L1 * L2 := by nlinarith
    have h1 : d / (m * Real.exp 1) ≤ 2 * d / (m * θ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : (d:ℝ) * (m * θ ^ 2) ≤ d * m * 1 := by
        rw [← mul_assoc]; apply mul_le_mul_of_nonneg_left hθ2le; positivity
      have h6 : (0:ℝ) ≤ d * m := by positivity
      have h7 : (d:ℝ) * m * 1 ≤ d * m * (2 * Real.exp 1) :=
        mul_le_mul_of_nonneg_left (by linarith) h6
      have h8 : (d:ℝ) * m * (2 * Real.exp 1) = 2 * d * (m * Real.exp 1) := by ring
      linarith
    have h2 : 2 * d / (m * θ ^ 2) ≤ 2 * d / (m * θ ^ 2) * (L1 * L2) := by
      have : 0 ≤ 2 * d / (m * θ ^ 2) := by positivity
      have := mul_le_mul_of_nonneg_left hL12 this
      linarith
    rw [hq2, mul_assoc]; linarith
  have hεge : 16 * Real.sqrt (d / (m * Real.exp 1)) ≤ ε := by
    rw [hεdef]
    gcongr
    linarith
  refine ⟨hεge, ?_⟩
  have hsq0 : 0 < Real.sqrt (d / (m * Real.exp 1)) := by
    apply Real.sqrt_pos.2; positivity
  have hεpos : 0 < ε := lt_of_lt_of_le (by positivity) hεge
  -- log(16 ℓ / ε) ≤ L2 / 2
  have hlogε : Real.log (16 * ℓ / ε) ≤ L2 / 2 := by
    have hpos : 0 < 16 * (ℓ:ℝ) / ε := by positivity
    have h1 : 16 * (ℓ:ℝ) / ε ≤ ℓ / Real.sqrt (d / (m * Real.exp 1)) := by
      rw [div_le_div_iff₀ hεpos hsq0]
      have : 16 * (ℓ:ℝ) * Real.sqrt (d / (m * Real.exp 1)) = ℓ * (16 * Real.sqrt (d / (m * Real.exp 1))) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hεge (by positivity)
    have h2 : (ℓ / Real.sqrt (d / (m * Real.exp 1))) ^ 2 = C := by
      rw [div_pow, Real.sq_sqrt (by positivity), hC]
      field_simp
    have h3 : Real.log (16 * ℓ / ε) ≤ Real.log (ℓ / Real.sqrt (d / (m * Real.exp 1))) :=
      Real.log_le_log hpos h1
    have h4 : Real.log C = 2 * Real.log (ℓ / Real.sqrt (d / (m * Real.exp 1))) := by
      rw [← h2, Real.log_pow]; norm_num
    rw [hL2d, h4]; linarith
  -- ε² = 256 (q1+q2)
  have hε2 : ε ^ 2 = 256 * (q1 + q2) := by
    rw [hεdef, mul_pow, Real.sq_sqrt (by
      have : 0 ≤ q2 := le_trans (by positivity) hq2ge
      linarith)]
    norm_num
  have hmε : m * ε ^ 2 / 32 = Real.log (A / δ) + 16 * d / θ ^ 2 * L1 * L2 := by
    rw [hε2, hq1, hq2]
    field_simp
    ring
  have hBpos : 0 < B := by linarith
  rw [Real.rpow_def_of_pos hBpos]
  have hlogAδ : Real.log (A / δ) = Real.log A - Real.log δ := Real.log_div hApos.ne' hδ.ne'
  have key : Real.log A + L1 * (32 * d / θ ^ 2 * Real.log (16 * ℓ / ε)) - m * ε ^ 2 / 32 ≤
      Real.log δ := by
    rw [hmε, hlogAδ]
    have : L1 * (32 * d / θ ^ 2 * Real.log (16 * ℓ / ε)) ≤ 16 * d / θ ^ 2 * L1 * L2 := by
      have hc : 0 ≤ L1 * (32 * d / θ ^ 2) := by
        have : (0:ℝ) ≤ 32 * d / θ ^ 2 := by positivity
        exact mul_nonneg (by linarith only [hL1]) this
      have := mul_le_mul_of_nonneg_left hlogε hc
      have e1 : L1 * (32 * d / θ ^ 2 * Real.log (16 * ℓ / ε)) =
          L1 * (32 * d / θ ^ 2) * Real.log (16 * ℓ / ε) := by ring
      have e2 : 16 * d / θ ^ 2 * L1 * L2 = L1 * (32 * d / θ ^ 2) * (L2 / 2) := by ring
      rw [e1, e2]; exact this
    linarith only [this]
  have hlhs : A * Real.exp (L1 * (32 * d / θ ^ 2 * Real.log (16 * ℓ / ε))) *
      Real.exp (-(m * ε ^ 2) / 32) =
      Real.exp (Real.log A + L1 * (32 * d / θ ^ 2 * Real.log (16 * ℓ / ε)) - m * ε ^ 2 / 32) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_log hApos, neg_div, Real.exp_neg]
    field_simp
  rw [← hL1d, hlhs]
  calc Real.exp (Real.log A + L1 * (32 * d / θ ^ 2 * Real.log (16 * ℓ / ε)) - m * ε ^ 2 / 32)
      ≤ Real.exp (Real.log δ) := Real.exp_le_exp.2 key
    _ = δ := Real.exp_log hδ
