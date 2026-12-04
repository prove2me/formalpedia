-- Prove2me | solution 1 for AdviceBonus.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T21:19:49.946605+00:00
-- url     : https://prove2.me/submissions/965a2bad-919f-4d58-a83d-1cf73485897b

import Mathlib
import Definitions.hex_7b.hex_f3.Def_AdviceBonus_Model
import Definitions.hex_17.hex_ba.Def_AdviceBonus_Advisor

open AdviceBonus

private lemma le_of_clamp01_le {t q : ℝ} (h1 : clamp01 t ≤ q) (h2 : clamp01 t < 1) : t ≤ q := by
  unfold clamp01 at h1 h2
  have hmin : min 1 t < 1 := lt_of_le_of_lt (le_max_right 0 (min 1 t)) h2
  have ht1 : t < 1 := by
    by_contra h
    push Not at h
    rw [min_eq_left h] at hmin
    exact lt_irrefl 1 hmin
  rw [min_eq_right ht1.le] at h1
  exact le_trans (le_max_right 0 t) h1

private lemma le_of_le_clamp01 {t q : ℝ} (h1 : q ≤ clamp01 t) (h2 : 0 < clamp01 t) : q ≤ t := by
  unfold clamp01 at h1 h2
  have hmin : 0 < min 1 t := by
    by_contra h
    push Not at h
    rw [max_eq_left h] at h2
    exact lt_irrefl 0 h2
  rw [max_eq_right hmin.le] at h1
  exact le_trans h1 (min_le_right 1 t)

private lemma clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clamp01
  exact ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 t)⟩

private lemma secondPayoff_step (w : ℝ) (hw : 0 < w) (sA sB : ℝ × ℝ) (m₁ : Firm) (q₂ : ℝ) :
    (cutoff2 w sA sB m₁ ≤ q₂ → cutoff2 w sA sB m₁ < 1 →
      ∀ m : Firm, secondPayoff w sA sB m₁ q₂ m ≤ secondPayoff w sA sB m₁ q₂ .A) ∧
    (q₂ ≤ cutoff2 w sA sB m₁ → 0 < cutoff2 w sA sB m₁ →
      ∀ m : Firm, secondPayoff w sA sB m₁ q₂ m ≤ secondPayoff w sA sB m₁ q₂ .B) := by
  cases m₁ with
  | A =>
    constructor
    · intro hle hlt m
      have ht : 1 / 2 - (sA.1 - sB.1 + sA.2) / (2 * w) ≤ q₂ :=
        le_of_clamp01_le hle hlt
      have hmul : (1 / 2 - (sA.1 - sB.1 + sA.2) / (2 * w)) * (2 * w) ≤ q₂ * (2 * w) :=
        mul_le_mul_of_nonneg_right ht (by linarith)
      have hdiv : (sA.1 - sB.1 + sA.2) / (2 * w) * (2 * w) = sA.1 - sB.1 + sA.2 :=
        div_mul_cancel₀ _ (by linarith)
      cases m with
      | A => exact le_rfl
      | B =>
        simp only [secondPayoff, AdviceBonus.comm, bonus, suit, ite_true, reduceCtorEq, ite_false]
        linarith
    · intro hle hpos m
      have ht : q₂ ≤ 1 / 2 - (sA.1 - sB.1 + sA.2) / (2 * w) :=
        le_of_le_clamp01 hle hpos
      have hmul : q₂ * (2 * w) ≤ (1 / 2 - (sA.1 - sB.1 + sA.2) / (2 * w)) * (2 * w) :=
        mul_le_mul_of_nonneg_right ht (by linarith)
      have hdiv : (sA.1 - sB.1 + sA.2) / (2 * w) * (2 * w) = sA.1 - sB.1 + sA.2 :=
        div_mul_cancel₀ _ (by linarith)
      cases m with
      | A =>
        simp only [secondPayoff, AdviceBonus.comm, bonus, suit, ite_true, reduceCtorEq, ite_false]
        linarith
      | B => exact le_rfl
  | B =>
    constructor
    · intro hle hlt m
      have ht : 1 / 2 - (sA.1 - sB.1 - sB.2) / (2 * w) ≤ q₂ :=
        le_of_clamp01_le hle hlt
      have hmul : (1 / 2 - (sA.1 - sB.1 - sB.2) / (2 * w)) * (2 * w) ≤ q₂ * (2 * w) :=
        mul_le_mul_of_nonneg_right ht (by linarith)
      have hdiv : (sA.1 - sB.1 - sB.2) / (2 * w) * (2 * w) = sA.1 - sB.1 - sB.2 :=
        div_mul_cancel₀ _ (by linarith)
      cases m with
      | A => exact le_rfl
      | B =>
        simp only [secondPayoff, AdviceBonus.comm, bonus, suit, ite_true, reduceCtorEq, ite_false]
        linarith
    · intro hle hpos m
      have ht : q₂ ≤ 1 / 2 - (sA.1 - sB.1 - sB.2) / (2 * w) :=
        le_of_le_clamp01 hle hpos
      have hmul : q₂ * (2 * w) ≤ (1 / 2 - (sA.1 - sB.1 - sB.2) / (2 * w)) * (2 * w) :=
        mul_le_mul_of_nonneg_right ht (by linarith)
      have hdiv : (sA.1 - sB.1 - sB.2) / (2 * w) * (2 * w) = sA.1 - sB.1 - sB.2 :=
        div_mul_cancel₀ _ (by linarith)
      cases m with
      | A =>
        simp only [secondPayoff, AdviceBonus.comm, bonus, suit, ite_true, reduceCtorEq, ite_false]
        linarith
      | B => exact le_rfl

private lemma continuous_secondPayoff (w : ℝ) (sA sB : ℝ × ℝ) (m₁ m₂ : Firm) :
    Continuous (fun q => secondPayoff w sA sB m₁ q m₂) := by
  cases m₁ <;> cases m₂ <;> simp only [secondPayoff, AdviceBonus.comm, bonus, suit, ite_true,
    ite_false, reduceCtorEq] <;> fun_prop

private lemma contValue_eq_ZA (D : Dist) (w : ℝ) (hw : 0 < w) (sA sB : ℝ × ℝ) :
    contValue D w sA sB .A = ZA D w sA sB := by
  unfold contValue ZA
  set a := q2A w sA sB
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := clamp01_mem_Icc _
  have hcont : ContinuousOn (fun q =>
      max (secondPayoff w sA sB .A q .A) (secondPayoff w sA sB .A q .B) * D.g q)
      (Set.Icc 0 1) :=
    (((continuous_secondPayoff w sA sB .A .A).max
      (continuous_secondPayoff w sA sB .A .B)).continuousOn).mul D.continuousOn
  have hi1 : IntervalIntegrable (fun q =>
      max (secondPayoff w sA sB .A q .A) (secondPayoff w sA sB .A q .B) * D.g q)
      MeasureTheory.volume 0 a :=
    (hcont.mono (Set.uIcc_subset_Icc (by norm_num) ha)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun q =>
      max (secondPayoff w sA sB .A q .A) (secondPayoff w sA sB .A q .B) * D.g q)
      MeasureTheory.volume a 1 :=
    (hcont.mono (Set.uIcc_subset_Icc ha (by norm_num))).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  congr 1
  · rcases eq_or_lt_of_le ha.1 with ha0 | ha_pos
    · simp [← ha0]
    · apply intervalIntegral.integral_congr
      intro q hq
      rw [Set.uIcc_of_le ha.1] at hq
      have hle := (secondPayoff_step w hw sA sB .A q).2 hq.2 ha_pos .A
      dsimp only
      rw [max_eq_right hle]
      simp [secondPayoff, AdviceBonus.comm, suit]
  · rcases eq_or_lt_of_le ha.2 with ha1 | ha_lt
    · simp [ha1]
    · apply intervalIntegral.integral_congr
      intro q hq
      rw [Set.uIcc_of_le ha.2] at hq
      have hle := (secondPayoff_step w hw sA sB .A q).1 hq.1 ha_lt .B
      dsimp only
      rw [max_eq_left hle]
      simp [secondPayoff, AdviceBonus.comm, bonus, suit]

private lemma contValue_eq_ZB (D : Dist) (w : ℝ) (hw : 0 < w) (sA sB : ℝ × ℝ) :
    contValue D w sA sB .B = ZB D w sA sB := by
  unfold contValue ZB
  set b := q2B w sA sB
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := clamp01_mem_Icc _
  have hcont : ContinuousOn (fun q =>
      max (secondPayoff w sA sB .B q .A) (secondPayoff w sA sB .B q .B) * D.g q)
      (Set.Icc 0 1) :=
    (((continuous_secondPayoff w sA sB .B .A).max
      (continuous_secondPayoff w sA sB .B .B)).continuousOn).mul D.continuousOn
  have hi1 : IntervalIntegrable (fun q =>
      max (secondPayoff w sA sB .B q .A) (secondPayoff w sA sB .B q .B) * D.g q)
      MeasureTheory.volume 0 b :=
    (hcont.mono (Set.uIcc_subset_Icc (by norm_num) hb)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun q =>
      max (secondPayoff w sA sB .B q .A) (secondPayoff w sA sB .B q .B) * D.g q)
      MeasureTheory.volume b 1 :=
    (hcont.mono (Set.uIcc_subset_Icc hb (by norm_num))).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  congr 1
  · rcases eq_or_lt_of_le hb.1 with hb0 | hb_pos
    · simp [← hb0]
    · apply intervalIntegral.integral_congr
      intro q hq
      rw [Set.uIcc_of_le hb.1] at hq
      have hle := (secondPayoff_step w hw sA sB .B q).2 hq.2 hb_pos .A
      dsimp only
      rw [max_eq_right hle]
      simp [secondPayoff, AdviceBonus.comm, bonus, suit]
  · rcases eq_or_lt_of_le hb.2 with hb1 | hb_lt
    · simp [hb1]
    · apply intervalIntegral.integral_congr
      intro q hq
      rw [Set.uIcc_of_le hb.2] at hq
      have hle := (secondPayoff_step w hw sA sB .B q).1 hq.1 hb_lt .B
      dsimp only
      rw [max_eq_left hle]
      simp [secondPayoff, AdviceBonus.comm, suit]

theorem solution (D : Dist) (w : ℝ) (hw : 0 < w) (sA sB : ℝ × ℝ) :
    (∀ m₁ : Firm, ∀ q₂ ∈ Set.Icc (0 : ℝ) 1,
      (cutoff2 w sA sB m₁ ≤ q₂ → cutoff2 w sA sB m₁ < 1 →
        ∀ m : Firm, secondPayoff w sA sB m₁ q₂ m ≤ secondPayoff w sA sB m₁ q₂ .A) ∧
      (q₂ ≤ cutoff2 w sA sB m₁ → 0 < cutoff2 w sA sB m₁ →
        ∀ m : Firm, secondPayoff w sA sB m₁ q₂ m ≤ secondPayoff w sA sB m₁ q₂ .B)) ∧
    (∀ q₁' ∈ Set.Icc (0 : ℝ) 1,
      (q1 D w sA sB ≤ q₁' → q1 D w sA sB < 1 →
        ∀ m : Firm, firstPayoff D w sA sB q₁' m ≤ firstPayoff D w sA sB q₁' .A) ∧
      (q₁' ≤ q1 D w sA sB → 0 < q1 D w sA sB →
        ∀ m : Firm, firstPayoff D w sA sB q₁' m ≤ firstPayoff D w sA sB q₁' .B)) := by
  constructor
  · intro m₁ q₂ _
    exact secondPayoff_step w hw sA sB m₁ q₂
  · intro q₁' _
    constructor
    · intro hle hlt m
      have ht : 1 / 2 - (sA.1 - sB.1 + ZA D w sA sB - ZB D w sA sB) / (2 * w) ≤ q₁' :=
        le_of_clamp01_le hle hlt
      have hmul : (1 / 2 - (sA.1 - sB.1 + ZA D w sA sB - ZB D w sA sB) / (2 * w)) * (2 * w) ≤
          q₁' * (2 * w) := mul_le_mul_of_nonneg_right ht (by linarith)
      have hdiv : (sA.1 - sB.1 + ZA D w sA sB - ZB D w sA sB) / (2 * w) * (2 * w) =
          sA.1 - sB.1 + ZA D w sA sB - ZB D w sA sB := div_mul_cancel₀ _ (by linarith)
      cases m with
      | A => exact le_rfl
      | B =>
        simp only [firstPayoff, AdviceBonus.comm, suit, contValue_eq_ZA D w hw sA sB,
          contValue_eq_ZB D w hw sA sB]
        linarith
    · intro hle hpos m
      have ht : q₁' ≤ 1 / 2 - (sA.1 - sB.1 + ZA D w sA sB - ZB D w sA sB) / (2 * w) :=
        le_of_le_clamp01 hle hpos
      have hmul : q₁' * (2 * w) ≤
          (1 / 2 - (sA.1 - sB.1 + ZA D w sA sB - ZB D w sA sB) / (2 * w)) * (2 * w) :=
        mul_le_mul_of_nonneg_right ht (by linarith)
      have hdiv : (sA.1 - sB.1 + ZA D w sA sB - ZB D w sA sB) / (2 * w) * (2 * w) =
          sA.1 - sB.1 + ZA D w sA sB - ZB D w sA sB := div_mul_cancel₀ _ (by linarith)
      cases m with
      | A =>
        simp only [firstPayoff, AdviceBonus.comm, suit, contValue_eq_ZA D w hw sA sB,
          contValue_eq_ZB D w hw sA sB]
        linarith
      | B => exact le_rfl
