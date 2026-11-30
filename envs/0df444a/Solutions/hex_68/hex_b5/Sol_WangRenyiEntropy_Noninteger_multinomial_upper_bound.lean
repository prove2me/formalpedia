-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.multinomial_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:54:21.651132+00:00
-- url     : https://prove2.me/submissions/a918d3f5-aa6b-4d9b-bdf7-658b5f1371f5

import Theorems.hex_0b.hex_61.Thm_WangRenyiEntropy_Noninteger_best_polynomial_approximation
import Theorems.hex_c9.hex_1f.Thm_WangRenyiEntropy_Noninteger_upper_success_of_mse
import Theorems.hex_9a.hex_b2.Thm_WangRenyiEntropy_Noninteger_poisson_to_multinomial
import Theorems.hex_9f.hex_7e.Thm_WangRenyiEntropy_Noninteger_poisson_inequalities

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open WangRenyiEntropy.Noninteger

lemma glueU_key (α G D ε y : ℝ) (hα : 0 < α) (hG : 0 < G) (hD : 1 ≤ D) (hε : 0 < ε)
    (hy : G ^ (1 / (2 * α)) * D ^ (max (1 / α) 1) / ε ^ (1 / α) ≤ y) :
    D ^ (max 2 (2 * α)) / y ^ (2 * α) ≤ ε ^ 2 / G := by
  set T := G ^ (1 / (2 * α)) * D ^ (max (1 / α) 1) / ε ^ (1 / α) with hT
  have hD0 : 0 < D := by linarith
  have hT0 : 0 < T := by positivity
  have hTpow : T ^ (2 * α) = G * D ^ (max 2 (2 * α)) / ε ^ 2 := by
    rw [hT, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hG.le, ← Real.rpow_mul hD0.le, ← Real.rpow_mul hε.le]
    have h1 : 1 / (2 * α) * (2 * α) = 1 := by field_simp
    have h2 : max (1 / α) 1 * (2 * α) = max 2 (2 * α) := by
      rw [max_mul_of_nonneg _ _ (by positivity)]
      congr 1 <;> field_simp
    have h3 : 1 / α * (2 * α) = (2:ℕ) := by push_cast; field_simp
    rw [h1, h2, h3, Real.rpow_one, Real.rpow_natCast]
  have hy0 : 0 < y := lt_of_lt_of_le hT0 hy
  have hle : T ^ (2 * α) ≤ y ^ (2 * α) := Real.rpow_le_rpow hT0.le hy (by positivity)
  calc D ^ (max 2 (2 * α)) / y ^ (2 * α) ≤ D ^ (max 2 (2 * α)) / T ^ (2 * α) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hle
    _ = ε ^ 2 / G := by
        rw [hTpow]; field_simp

lemma glueU_tail (n : ℝ) (hn : 4 ≤ n) :
    Real.rpow (Real.exp 1 / Real.rpow (1 + 1) (1 + 1)) (2 * n) ≤ 1 / 12 := by
  have h4 : Real.rpow (1 + 1) (1 + 1) = 4 := by
    rw [show (1:ℝ) + 1 = ((2:ℕ):ℝ) by norm_num, Real.rpow_eq_pow, Real.rpow_natCast]; norm_num
  rw [h4, Real.rpow_eq_pow]
  have he := Real.exp_one_lt_d9
  have hb0 : 0 < Real.exp 1 / 4 := by positivity
  have hb1 : Real.exp 1 / 4 < 1 := by rw [div_lt_one (by norm_num)]; linarith
  have hb : Real.exp 1 / 4 ≤ 0.68 := by rw [div_le_iff₀ (by norm_num)]; linarith
  calc (Real.exp 1 / 4) ^ (2 * n) ≤ (Real.exp 1 / 4) ^ ((8:ℕ):ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le (by push_cast; linarith)
    _ = (Real.exp 1 / 4) ^ (8:ℕ) := Real.rpow_natCast _ _
    _ ≤ (0.68:ℝ) ^ (8:ℕ) := pow_le_pow_left₀ hb0.le hb 8
    _ ≤ 1 / 12 := by norm_num

lemma glueU_enn (s t : ℝ≥0∞) (h : ENNReal.ofReal (1 - 1 / 12) ≤ s + t) (ht : t ≤ 1 / 12) :
    (2 / 3 : ℝ≥0∞) ≤ s := by
  by_contra hs
  push Not at hs
  have h1 : s + t < 2 / 3 + 1 / 12 :=
    ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp) ht) hs ht
  have h2 : (2 / 3 : ℝ≥0∞) + 1 / 12 ≤ ENNReal.ofReal (1 - 1 / 12) := by
    have e : (2 / 3 : ℝ≥0∞) + 1 / 12 = ENNReal.ofReal (2 / 3 + 1 / 12) := by
      rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    rw [e]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  exact absurd (lt_of_le_of_lt h (lt_of_lt_of_le h1 h2)) (lt_irrefl _)

lemma glueU_log_le_two_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.log_rpow hs]; congr 1
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hx.le]
  rw [h2]; linarith

lemma glueU_rateA_ge (α : ℝ) (hα : 0 < α) (d : ℕ) (ε : ℝ) (hd : (2:ℝ) ≤ d) (hε : 0 < ε)
    (hε1 : ε ≤ 1) : Real.sqrt d / 2 ≤ rateA α d ε := by
  unfold rateA
  have hd0 : (0:ℝ) < d := by linarith
  have hlog : 0 < Real.log d := Real.log_pos (by linarith)
  have hpow : (d:ℝ) ≤ Real.rpow d (max (1 / α) 1) := by
    have := Real.rpow_le_rpow_of_exponent_le (x := (d:ℝ)) (by linarith) (le_max_right (1/α) 1)
    simpa using this
  have he1 : Real.rpow ε (1 / α) ≤ 1 := Real.rpow_le_one hε.le hε1 (by positivity)
  have he0 : 0 < Real.rpow ε (1 / α) := Real.rpow_pos_of_pos hε _
  have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hl2 := glueU_log_le_two_sqrt d hd0
  have hden : Real.rpow ε (1 / α) * Real.log d ≤ 2 * Real.sqrt d := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  have hdd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
  calc Real.sqrt d / 2 * (Real.rpow ε (1 / α) * Real.log d) ≤ Real.sqrt d / 2 * (2 * Real.sqrt d) := by
        gcongr
    _ = d := by linear_combination hdd
    _ ≤ _ := hpow


theorem solution (α : ℝ) (hα : NonintegerOrder α) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ n : ℕ, (n : ℝ) ≤ C * (rateA α d ε + rateB α d ε) ∧
        MultinomialAchievable α ε d n := by
  have hα0 : 0 < α := hα.1
  have hα1 : α ≠ 1 := by
    have := hα.2 1
    simpa using this
  obtain ⟨hex, c, hc⟩ := best_polynomial_approximation α hα
  have hc1 : 1 ≤ c := hc.1
  have hJ : (0:ℝ) < (taylorDegree α : ℝ) := by unfold taylorDegree; positivity
  have hCα : 0 < estimatorConstant α c := by
    unfold estimatorConstant; have : (0:ℝ) < c := by linarith
    positivity
  have hm : 0 < min 1 (|1 - α| ^ 2) := by
    have : 0 < |1 - α| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hα1))
    exact lt_min one_pos (by positivity)
  set m := min 1 (|1 - α| ^ 2) with hm_def
  set Cα := estimatorConstant α c with hCα_def
  set G := 96 * Cα ^ 4 / m with hG_def
  have hG : 0 < G := by positivity
  refine ⟨4 * G ^ (1 / (2 * α)) + 4 * G + 17, by positivity, 4, by norm_num, ?_⟩
  intro d hd ε hε hε1
  have hdR : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ d := le_trans (by norm_num) hd
  have hd0 : (0:ℝ) < d := by linarith
  obtain ⟨Q, hQ⟩ := hex (approximationDegree d) (le_max_right _ _)
  have hRA := glueU_rateA_ge α hα0 d ε (by linarith) hε hε1
  have hsq : (2:ℝ) ≤ Real.sqrt d := by
    rw [show (2:ℝ) = Real.sqrt 4 by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hdR
  have hA1 : 1 ≤ rateA α d ε := by linarith
  have hB0 : 0 ≤ rateB α d ε := by
    unfold rateB; exact div_nonneg (Real.rpow_nonneg hd0.le _) (by positivity)
  set A := rateA α d ε with hA_def
  set B := rateB α d ε with hB_def
  have hGa : 0 < G ^ (1 / (2 * α)) := Real.rpow_pos_of_pos hG _
  set n : ℝ := G ^ (1 / (2 * α)) * A + G * B + 4 with hn_def
  have hGA0 : 0 ≤ G ^ (1 / (2 * α)) * A := by positivity
  have hGB0 : 0 ≤ G * B := by positivity
  have hn4 : 4 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hlog : 0 < Real.log d := Real.log_pos (by linarith)
  have hL : Real.log d ≤ logScale d := by
    unfold logScale
    rw [Real.log_mul (Real.exp_pos 1).ne' hd0.ne', Real.log_exp]; linarith
  have hLpos : 0 < logScale d := lt_of_lt_of_le hlog hL
  -- first term
  have hX : Real.rpow d (max 2 (2 * α)) / Real.rpow (n * logScale d) (2 * α) ≤ ε ^ 2 / G := by
    simp only [Real.rpow_eq_pow]
    apply glueU_key α G d ε (n * logScale d) hα0 hG (by linarith) hε
    have hAL : (d:ℝ) ^ (max (1 / α) 1) / ε ^ (1 / α) ≤ A * logScale d := by
      have hAeq : A * Real.log d = (d:ℝ) ^ (max (1 / α) 1) / ε ^ (1 / α) := by
        rw [hA_def]; unfold rateA; simp only [Real.rpow_eq_pow]
        have : 0 < ε ^ (1 / α) := Real.rpow_pos_of_pos hε _
        field_simp
      rw [← hAeq]; exact mul_le_mul_of_nonneg_left hL (by linarith)
    calc G ^ (1 / (2 * α)) * (d:ℝ) ^ (max (1 / α) 1) / ε ^ (1 / α)
        = G ^ (1 / (2 * α)) * ((d:ℝ) ^ (max (1 / α) 1) / ε ^ (1 / α)) := by ring
      _ ≤ G ^ (1 / (2 * α)) * (A * logScale d) := by gcongr
      _ = (G ^ (1 / (2 * α)) * A) * logScale d := by ring
      _ ≤ n * logScale d := by gcongr; linarith
  have hY : (if 1 / 2 < α then Real.rpow d |1 - 1 / α| / n else 0) ≤ ε ^ 2 / G := by
    split_ifs
    · have hDp : 0 < Real.rpow d |1 - 1 / α| := Real.rpow_pos_of_pos hd0 _
      have hnB : G * (Real.rpow d |1 - 1 / α| / ε ^ 2) ≤ n := by
        have : G * B ≤ n := by linarith
        simpa [hB_def, rateB] using this
      calc Real.rpow d |1 - 1 / α| / n
          ≤ Real.rpow d |1 - 1 / α| / (G * (Real.rpow d |1 - 1 / α| / ε ^ 2)) :=
            div_le_div_of_nonneg_left hDp.le (by positivity) hnB
        _ = ε ^ 2 / G := by
          generalize Real.rpow d |1 - 1 / α| = D at hDp ⊢; field_simp
    · positivity
  have hsmall : Cα ^ 4 *
      (Real.rpow d (max 2 (2 * α)) / Real.rpow (n * logScale d) (2 * α) +
        if 1 / 2 < α then Real.rpow d |1 - 1 / α| / n else 0) ≤
        (1 / 12) * m * ε ^ 2 / 4 := by
    calc _ ≤ Cα ^ 4 * (ε ^ 2 / G + ε ^ 2 / G) := by gcongr
      _ = (1 / 12) * m * ε ^ 2 / 4 := by rw [hG_def]; field_simp; ring
  have hsucc := upper_success_of_mse α c hα hc d hd1 Q hQ ε hε hε1 n (1 / 12) hn0
    (by norm_num) hsmall
  obtain ⟨Aest, hAest⟩ := poisson_to_multinomial d n hn0.le (Nat.ceil (4 * n))
    (entropyEstimate α n d Q)
  refine ⟨Nat.ceil (4 * n), ?_, Aest, fun p => ?_⟩
  · have h1 : (Nat.ceil (4 * n) : ℝ) ≤ 4 * n + 1 := (Nat.ceil_lt_add_one (by linarith)).le
    have hGa' : 0 ≤ G ^ (1 / (2 * α)) * B := by positivity
    have hGA' : 0 ≤ G * A := by positivity
    calc (Nat.ceil (4 * n) : ℝ) ≤ 4 * n + 1 := h1
      _ = 4 * (G ^ (1 / (2 * α)) * A) + 4 * (G * B) + 17 := by rw [hn_def]; ring
      _ ≤ (4 * G ^ (1 / (2 * α)) + 4 * G + 17) * (A + B) := by nlinarith
  · have h1 := hsucc p
    have h2 := hAest p (entropy α p) ε
    have htail : poissonMeasure (Real.toNNReal (2 * n)) {k | Nat.ceil (4 * n) < k} ≤ 1 / 12 := by
      have H := poisson_inequalities (Real.toNNReal (2 * n)) 1 le_rfl 1 (1/2) one_pos
        (by norm_num) (by norm_num)
      simp only at H
      have h7 := H.2.2.2.2.2.2.1
      have hM : ((Real.toNNReal (2 * n) : NNReal) : ℝ) = 2 * n := Real.coe_toNNReal _ (by positivity)
      rw [hM] at h7
      calc poissonMeasure (Real.toNNReal (2 * n)) {k | Nat.ceil (4 * n) < k}
          ≤ poissonMeasure (Real.toNNReal (2 * n)) {x : ℕ | (1 + 1) * (2 * n) ≤ (x : ℝ)} := by
            apply measure_mono
            intro k hk
            simp only [Set.mem_setOf_eq] at hk ⊢
            have h3 : (Nat.ceil (4 * n) : ℝ) < k := by exact_mod_cast hk
            have h4 := Nat.le_ceil (4 * n)
            linarith
        _ ≤ ENNReal.ofReal (Real.rpow (Real.exp 1 / Real.rpow (1 + 1) (1 + 1)) (2 * n)) := h7
        _ ≤ ENNReal.ofReal (1 / 12) := ENNReal.ofReal_le_ofReal (glueU_tail n hn4)
        _ = 1 / 12 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
    exact glueU_enn _ _ (h1.trans h2) htail
