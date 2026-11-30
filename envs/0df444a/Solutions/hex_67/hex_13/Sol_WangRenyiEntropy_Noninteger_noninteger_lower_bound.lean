-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.noninteger_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:50:31.722004+00:00
-- url     : https://prove2.me/submissions/9b8409e9-46c0-4cca-8106-46e38959a90d

import Theorems.hex_8a.hex_58.Thm_WangRenyiEntropy_Noninteger_poisson_word_lower_bound
import Theorems.hex_5d.hex_31.Thm_WangRenyiEntropy_Noninteger_prefix_reduction
import Theorems.hex_16.hex_f9.Thm_WangRenyiEntropy_Noninteger_parametric_lower_bound
import Theorems.hex_9f.hex_7e.Thm_WangRenyiEntropy_Noninteger_poisson_inequalities

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open WangRenyiEntropy.Noninteger

lemma glue_log_le_two_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [← Real.log_rpow hs]; congr 1
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hx.le]
  rw [h2]; linarith

lemma glue_rateA_ge (α : ℝ) (hα : 0 < α) (d : ℕ) (ε : ℝ) (hd : (2:ℝ) ≤ d) (hε : 0 < ε)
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
  have hl2 := glue_log_le_two_sqrt d hd0
  have hden : Real.rpow ε (1 / α) * Real.log d ≤ 2 * Real.sqrt d := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  have hdd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd0.le
  calc Real.sqrt d / 2 * (Real.rpow ε (1 / α) * Real.log d) ≤ Real.sqrt d / 2 * (2 * Real.sqrt d) := by
        gcongr
    _ = d := by linear_combination hdd
    _ ≤ _ := hpow

lemma glue_exp3 : Real.exp (-3) ≤ 1 / 15 := by
  have h := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (2.7182818283:ℝ)^3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h.le 3
  have : (15:ℝ) ≤ Real.exp 3 := by rw [h3]; nlinarith
  rw [Real.exp_neg]
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) this

lemma glue_tail (n : ℕ) :
    poissonMeasure (Real.toNNReal (2 * n + 24)) {k | k < n} ≤ (1 / 15 : ℝ≥0∞) := by
  have H := poisson_inequalities (Real.toNNReal (2 * n + 24)) 1 le_rfl 1 (1/2) one_pos
    (by norm_num) (by norm_num)
  simp only at H
  have h8 := H.2.2.2.2.2.2.2
  have hM : ((Real.toNNReal (2 * n + 24) : NNReal) : ℝ) = 2 * n + 24 :=
    Real.coe_toNNReal _ (by positivity)
  rw [hM] at h8
  calc poissonMeasure (Real.toNNReal (2 * n + 24)) {k | k < n}
      ≤ poissonMeasure (Real.toNNReal (2 * n + 24)) {x : ℕ | (x : ℝ) ≤ (1 - 1/2) * (2 * n + 24)} := by
        apply measure_mono
        intro k hk
        simp only [Set.mem_setOf_eq] at hk ⊢
        have : (k:ℝ) < n := by exact_mod_cast hk
        linarith
    _ ≤ ENNReal.ofReal (Real.exp (-((1/2:ℝ) ^ 2) * (2 * n + 24) / 2)) := h8
    _ ≤ ENNReal.ofReal (1 / 15) := by
        apply ENNReal.ofReal_le_ofReal
        refine le_trans (Real.exp_le_exp.mpr ?_) glue_exp3
        have : (0:ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
    _ = 1 / 15 := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

lemma glue_enn (s t : ℝ≥0∞) (hs : s < 3 / 5) (ht : t ≤ 1 / 15) : s + t < 2 / 3 := by
  have h : (3 / 5 : ℝ≥0∞) + 1 / 15 = 2 / 3 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp [ENNReal.add_eq_top, ENNReal.div_eq_top]) (by simp [ENNReal.div_eq_top])]
    rw [ENNReal.toReal_add (by simp [ENNReal.div_eq_top]) (by simp [ENNReal.div_eq_top])]
    simp [ENNReal.toReal_div]; norm_num
  calc s + t < 3 / 5 + 1 / 15 := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp) ht) hs ht
    _ = 2 / 3 := h

theorem solution (α : ℝ) (hα : NonintegerOrder α) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ n : ℕ, (n : ℝ) < c * rateA α d ε →
      ∀ A : Estimator (Word d n), ∃ p : Law d,
        successProbability (multinomialLaw n p) A (entropy α p) ε < (2 / 3 : ℝ≥0∞) := by
  have hα1 : α ≠ 1 := by
    have := hα.2 1
    simpa using this
  obtain ⟨cL, hcL, dL, hdL, εL, hεL, hεL', HL⟩ := poisson_word_lower_bound α hα
  obtain ⟨cP, hcP, dP, hdP, εP, hεP, hεP', HP⟩ := parametric_lower_bound α hα.1 hα1
  refine ⟨min (cL / 4) cP, lt_min (by positivity) hcP,
    max dL (max dP (Nat.ceil ((96 / cL) ^ 2) + 2)), le_trans hdL (le_max_left _ _),
    min εL εP, lt_min hεL hεP, le_trans (min_le_left _ _) hεL', ?_⟩
  intro d hd ε hε hεle n hn A
  have hdL' : dL ≤ d := le_trans (le_max_left _ _) hd
  have hdP' : dP ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd3 : Nat.ceil ((96 / cL) ^ 2) + 2 ≤ d :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hdge2 : (2 : ℝ) ≤ d := by exact_mod_cast le_trans hdL hdL'
  have hεL1 : ε ≤ εL := le_trans hεle (min_le_left _ _)
  have hεP1 : ε ≤ εP := le_trans hεle (min_le_right _ _)
  have hε1 : ε ≤ 1 := by linarith
  have hc0 : 0 ≤ min (cL / 4) cP := le_of_lt (lt_min (by positivity) hcP)
  by_cases hcase : 1 < α ∧ rateA α d ε < rateB α d ε
  · apply HP d hdP' ε hε hεP1 n _ A
    calc (n : ℝ) < min (cL / 4) cP * rateA α d ε := hn
      _ ≤ min (cL / 4) cP * rateB α d ε := by gcongr; exact hcase.2.le
      _ ≤ cP * rateB α d ε := by
          gcongr
          · unfold rateB; exact div_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity)
          · exact min_le_right _ _
  · have hAB : 1 < α → rateB α d ε ≤ rateA α d ε := by
      intro h; by_contra h'; exact hcase ⟨h, lt_of_not_ge h'⟩
    obtain ⟨A', hA'⟩ := prefix_reduction d n A
    have hRA := glue_rateA_ge α hα.1 d ε hdge2 hε hε1
    have hsq : 96 / cL ≤ Real.sqrt d := by
      rw [show (96 / cL) = Real.sqrt ((96 / cL) ^ 2) by
        rw [Real.sqrt_sq (by positivity)]]
      apply Real.sqrt_le_sqrt
      have h1 := Nat.le_ceil ((96 / cL) ^ 2)
      have h2 : ((Nat.ceil ((96 / cL) ^ 2) + 2 : ℕ) : ℝ) ≤ d := by exact_mod_cast hd3
      push_cast at h2; linarith
    have hAbig : 48 / cL ≤ rateA α d ε := by
      have : 48 / cL = (96 / cL) / 2 := by ring
      linarith
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hM : 2 * (n:ℝ) + 24 ≤ cL * rateA α d ε := by
      have h1 : (n:ℝ) < cL / 4 * rateA α d ε :=
        lt_of_lt_of_le hn (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith [Real.sqrt_nonneg (d:ℝ)]))
      have h2 : 24 ≤ cL / 2 * rateA α d ε := by
        have := mul_le_mul_of_nonneg_left hAbig (le_of_lt (half_pos hcL))
        rw [show cL / 2 * (48 / cL) = 24 by field_simp; ring] at this
        linarith
      linarith
    obtain ⟨p, hp⟩ := HL d hdL' ε hε hεL1 hAB (2 * n + 24) (by positivity) hM A'
    refine ⟨p, ?_⟩
    calc successProbability (multinomialLaw n p) A (entropy α p) ε
        ≤ successProbability (poissonWordLaw (2 * n + 24) p) A' (entropy α p) ε +
          poissonMeasure (Real.toNNReal (2 * n + 24)) {k | k < n} :=
          hA' (2 * n + 24) p (entropy α p) ε (by positivity)
      _ < 2 / 3 := glue_enn _ _ hp (glue_tail n)
