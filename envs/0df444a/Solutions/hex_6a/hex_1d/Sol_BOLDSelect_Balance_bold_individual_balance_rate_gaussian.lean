-- Prove2me | solution 1 for BOLDSelect.Balance.bold_individual_balance_rate_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:40:29.535195+00:00
-- url     : https://prove2.me/submissions/23e44f0c-e70d-40a8-b37c-00194421e2a4

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_b6.hex_12.Thm_BOLDSelect_Balance_bold_choice_gaussian
import Theorems.hex_11.hex_ff.Thm_BOLDSelect_Balance_bold_suboptimal_gap_lil_gaussian
import Theorems.hex_bc.hex_fd.Thm_BOLDSelect_Balance_bold_sampleMean_lil_rate_gaussian
import Theorems.hex_f2.hex_ef.Thm_BOLDSelect_Balance_bold_learns_normal_optimal_allocation

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma w4_ratio (δ δ' d d' e : ℝ) (hδ' : δ' ≠ 0) (he0 : 0 ≤ e) (he : e ≤ |δ'| / 2)
    (hd : |d - δ| ≤ e) (hd' : |d' - δ'| ≤ e) :
    |d ^ 2 / d' ^ 2 - δ ^ 2 / δ' ^ 2| ≤ 12 * (|δ| + |δ'|) ^ 3 / δ' ^ 4 * e := by
  have hA : 0 < |δ'| := abs_pos.2 hδ'
  set A := |δ| + |δ'| with hAdef
  have hA0 : |δ'| ≤ A := by simp only [hAdef]; linarith [abs_nonneg δ]
  have hd'1 : |δ'| / 2 ≤ |d'| := by
    have := abs_sub_abs_le_abs_sub δ' d'
    rw [abs_sub_comm] at this; linarith
  have hd'0 : d' ≠ 0 := by intro h; rw [h, abs_zero] at hd'1; linarith
  have hd2 : δ' ^ 2 / 4 ≤ d' ^ 2 := by
    have : (|δ'| / 2) ^ 2 ≤ |d'| ^ 2 := pow_le_pow_left₀ (by positivity) hd'1 2
    rw [div_pow, sq_abs, sq_abs] at this; linarith
  have key : d ^ 2 / d' ^ 2 - δ ^ 2 / δ' ^ 2 =
      (d * δ' - δ * d') * (d * δ' + δ * d') / (d' ^ 2 * δ' ^ 2) := by
    field_simp; ring
  have hden : 0 < d' ^ 2 * δ' ^ 2 := by positivity
  rw [key, abs_div, abs_mul, abs_of_pos hden]
  have h1 : |d * δ' - δ * d'| ≤ e * A := by
    have : d * δ' - δ * d' = (d - δ) * δ' - δ * (d' - δ') := by ring
    rw [this]
    calc |(d - δ) * δ' - δ * (d' - δ')| ≤ |(d - δ) * δ'| + |δ * (d' - δ')| := abs_sub _ _
      _ = |d - δ| * |δ'| + |δ| * |d' - δ'| := by rw [abs_mul, abs_mul]
      _ ≤ e * |δ'| + |δ| * e := add_le_add (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hd' (abs_nonneg _))
      _ = e * A := by simp only [hAdef]; ring
  have h2 : |d * δ' + δ * d'| ≤ 3 * A ^ 2 := by
    have hd1 : |d| ≤ A := by
      have := abs_sub_abs_le_abs_sub d δ; simp only [hAdef]; linarith
    have hd2' : |d'| ≤ 2 * A := by
      have := abs_sub_abs_le_abs_sub d' δ'; linarith
    calc |d * δ' + δ * d'| ≤ |d * δ'| + |δ * d'| := abs_add_le _ _
      _ = |d| * |δ'| + |δ| * |d'| := by rw [abs_mul, abs_mul]
      _ ≤ A * A + A * (2 * A) := add_le_add (mul_le_mul hd1 hA0 (abs_nonneg _) (by positivity))
          (mul_le_mul (by simp only [hAdef]; linarith [abs_nonneg δ']) hd2' (abs_nonneg _) (by positivity))
      _ = 3 * A ^ 2 := by ring
  rw [div_le_iff₀ hden]
  have h3 : |d * δ' - δ * d'| * |d * δ' + δ * d'| ≤ e * A * (3 * A ^ 2) :=
    mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have h4 : δ' ^ 4 / 4 ≤ d' ^ 2 * δ' ^ 2 := by
    have := mul_le_mul_of_nonneg_right hd2 (sq_nonneg δ'); nlinarith
  have h5 : 12 * A ^ 3 / δ' ^ 4 * e * (δ' ^ 4 / 4) = e * A * (3 * A ^ 2) := by
    field_simp; ring
  have h6 : 0 ≤ 12 * A ^ 3 / δ' ^ 4 * e := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 h6]

lemma w4_argmax {M : ℕ} (θ : Fin M → ℝ) (b : Fin M) (h : ∀ x, x ≠ b → θ x < θ b) :
    argmaxSet θ = {b} := by
  ext y
  simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hy; by_contra hne; exact absurd (hy b) (not_le.2 (h y hne))
  · rintro rfl z; by_cases hz : z = y
    · rw [hz]
    · exact (h z hz).le

lemma w4_h_tendsto :
    Tendsto (fun n : ℕ => Real.sqrt (Real.log (Real.log n) / n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => Real.log (Real.log n) / n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have : 1 ≤ Real.log n := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_d9]
      exact div_nonneg (Real.log_nonneg this) (by linarith)
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have : 1 ≤ Real.log n := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_d9]
      apply div_le_div_of_nonneg_right _ (by linarith)
      have := Real.log_le_sub_one_of_pos (show 0 < Real.log n by linarith)
      linarith
  have := (Real.continuous_sqrt.tendsto 0).comp h3
  rw [Real.sqrt_zero] at this
  exact this

lemma w4_exp2 : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith [Real.exp_pos 1]

lemma w4_loglog (n : ℕ) (hn : 8 ≤ n) :
    Real.log 2 ≤ Real.log (Real.log n) ∧
      Real.log (Real.log (2 * n)) ≤ 2 * Real.log (Real.log n) := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : 2 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact w4_exp2.trans hn'
  have h1 : Real.log 2 ≤ Real.log (Real.log n) := Real.log_le_log (by norm_num) hlogn
  refine ⟨h1, ?_⟩
  have hlog2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
  have h2 : Real.log (2 * n) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) (by linarith)]; linarith
  have h3 : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  calc Real.log (Real.log (2 * n)) ≤ Real.log (2 * Real.log n) := Real.log_le_log h3 h2
    _ = Real.log 2 + Real.log (Real.log n) := Real.log_mul (by norm_num) (by linarith)
    _ ≤ 2 * Real.log (Real.log n) := by linarith

lemma w4_cnt_succ {M : ℕ} (xs : ℕ → Fin M) (t : ℕ) (z : Fin M) :
    sampleCount xs (t + 1) z = sampleCount xs t z + if xs t = z then 1 else 0 := by
  unfold sampleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma w4_const {M : ℕ} (xs : ℕ → Fin M) (x : Fin M) (t : ℕ) :
    ∀ n, (∀ m, t ≤ m → m < t + n → xs m ≠ x) → sampleCount xs (t + n) x = sampleCount xs t x := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [← add_assoc, w4_cnt_succ, if_neg (h _ (by omega) (by omega)), add_zero]
    exact ih (fun m h1 h2 => h m h1 (by omega))

lemma w5_core (dz0 dz1 dy0 dy1 Az0 Az1 Ay0 Ay1 Le q : ℝ)
    (hAz1 : 0 < Az1) (hAy1 : 0 < Ay1) (hAz : Az1 ≤ Az0) (hAz' : Az0 ≤ (1 + q) * Az1)
    (hAy : Ay1 ≤ Ay0) (hdz0 : dz0 ≠ 0) (hdy0 : dy0 ≠ 0)
    (harg : dz0 ^ 2 / Az0 ≤ dy0 ^ 2 / Ay0)
    (hz : |dz1 ^ 2 / dz0 ^ 2 - 1| ≤ Le) (hy : |dy1 ^ 2 / dy0 ^ 2 - 1| ≤ Le)
    (hq0 : 0 ≤ q) (hLe0 : 0 ≤ Le) (ha : Le + q ≤ 1 / 5) :
    dz1 ^ 2 / Az1 ≤ (1 + 4 * (Le + q)) * (dy1 ^ 2 / Ay1) := by
  have hAz0 : 0 < Az0 := lt_of_lt_of_le hAz1 hAz
  have hAy0 : 0 < Ay0 := lt_of_lt_of_le hAy1 hAy
  have hdz0' : 0 < dz0 ^ 2 := by positivity
  have hdy0' : 0 < dy0 ^ 2 := by positivity
  rw [abs_le] at hz hy
  have hz' : dz1 ^ 2 ≤ (1 + Le) * dz0 ^ 2 := by
    have := hz.2
    rw [sub_le_iff_le_add, div_le_iff₀ hdz0'] at this
    linarith
  have hy' : (1 - Le) * dy0 ^ 2 ≤ dy1 ^ 2 := by
    have h1 : 1 - Le ≤ dy1 ^ 2 / dy0 ^ 2 := by linarith [hy.1]
    rwa [le_div_iff₀ hdy0'] at h1
  have hG : 0 ≤ dy1 ^ 2 / Ay1 := by positivity
  have k1 : dz1 ^ 2 / Az1 ≤ (1 + Le) * (1 + q) * (dz0 ^ 2 / Az0) := by
    rw [div_le_iff₀ hAz1]
    have e : (1 + Le) * (1 + q) * (dz0 ^ 2 / Az0) * Az1 =
        (1 + Le) * dz0 ^ 2 * ((1 + q) * Az1 / Az0) := by field_simp
    rw [e]
    have : 1 ≤ (1 + q) * Az1 / Az0 := by rw [le_div_iff₀ hAz0]; linarith
    have h0 : 0 ≤ (1 + Le) * dz0 ^ 2 := by positivity
    nlinarith
  have k2 : dz0 ^ 2 / Az0 ≤ dy0 ^ 2 / Ay1 :=
    harg.trans (div_le_div_of_nonneg_left hdy0'.le hAy1 hAy)
  have k3 : (1 - Le) * (dy0 ^ 2 / Ay1) ≤ dy1 ^ 2 / Ay1 := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hy' hAy1.le
  set G := dy1 ^ 2 / Ay1
  set Q := dy0 ^ 2 / Ay1
  have hQ : 0 ≤ Q := by positivity
  -- (1+Le)(1+q) Q ≤ (1+4a) (1-Le) Q ≤ (1+4a) G
  have k4 : (1 + Le) * (1 + q) ≤ (1 + 4 * (Le + q)) * (1 - Le) := by nlinarith
  have k5 : (1 + Le) * (1 + q) * Q ≤ (1 + 4 * (Le + q)) * ((1 - Le) * Q) := by
    have := mul_le_mul_of_nonneg_right k4 hQ; linarith
  have k6 : (1 + 4 * (Le + q)) * ((1 - Le) * Q) ≤ (1 + 4 * (Le + q)) * G :=
    mul_le_mul_of_nonneg_left k3 (by linarith)
  have k7 : (1 + Le) * (1 + q) * (dz0 ^ 2 / Az0) ≤ (1 + Le) * (1 + q) * Q :=
    mul_le_mul_of_nonneg_left k2 (by positivity)
  linarith

lemma w5_argmin {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hN : ∀ x, 0 < N x) (b : Fin M)
    (hb : argmaxSet θ = {b}) (c : Fin M) (hc : BOLDChoice Fam N θ c) (hcb : c ≠ b)
    (x : Fin M) (hx : x ≠ b) :
    (θ c - θ b) ^ 2 / ((s b : ℝ) / N b + (s c : ℝ) / N c) ≤
      (θ x - θ b) ^ 2 / ((s b : ℝ) / N b + (s x : ℝ) / N x) := by
  have h := (bold_choice_gaussian Fam s hs hFam N θ hN b hb c).1 hc
  by_cases hcond : (N b : ℝ) ^ 2 / s b < ∑ x ∈ Finset.univ.erase b, (N x : ℝ) ^ 2 / s x
  · exact absurd (h.1 hcond) hcb
  · exact (h.2 hcond).2 x hx

lemma w5_last {M : ℕ} (xs : ℕ → Fin M) (x : Fin M) (t : ℕ) :
    ∀ n, sampleCount xs t x < sampleCount xs (t + n) x →
      ∃ m, t ≤ m ∧ m < t + n ∧ xs m = x ∧ ∀ m', m < m' → m' < t + n → xs m' ≠ x := by
  intro n
  induction n with
  | zero => intro h; exact absurd h (lt_irrefl _)
  | succ n ih =>
    intro h
    by_cases hx : xs (t + n) = x
    · exact ⟨t + n, by omega, by omega, hx, fun m' h1 h2 => by omega⟩
    · rw [← add_assoc, w4_cnt_succ, if_neg hx, add_zero] at h
      obtain ⟨m, h1, h2, h3, h4⟩ := ih h
      refine ⟨m, h1, by omega, h3, fun m' h5 h6 => ?_⟩
      by_cases he : m' = t + n
      · rw [he]; exact hx
      · exact h4 m' h5 (by omega)

lemma w5_cnt_le_add {M : ℕ} (xs : ℕ → Fin M) (x : Fin M) (t : ℕ) :
    ∀ k, sampleCount xs (t + k) x ≤ sampleCount xs t x + k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, w4_cnt_succ]
    split_ifs <;> omega

lemma w5_mono {M : ℕ} (xs : ℕ → Fin M) (x : Fin M) {t t' : ℕ} (h : t ≤ t') :
    sampleCount xs t x ≤ sampleCount xs t' x := by
  unfold sampleCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

lemma w5_term (s N0 N1 m ct : ℝ) (hs : 0 ≤ s) (hct : 0 < ct) (h1 : ct ≤ N0) (h2 : N0 ≤ N1)
    (h3 : N1 ≤ N0 + m) : s / N0 - s / N1 ≤ m / ct * (s / N1) := by
  have hN0 : 0 < N0 := lt_of_lt_of_le hct h1
  have hN1 : 0 < N1 := lt_of_lt_of_le hN0 h2
  have e : s / N0 - s / N1 = (N1 - N0) / N0 * (s / N1) := by field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg hs hN1.le)
  calc (N1 - N0) / N0 ≤ m / N0 := div_le_div_of_nonneg_right (by linarith) hN0.le
    _ ≤ m / ct := div_le_div_of_nonneg_left (by linarith) hct h1

lemma w5_hmono2 (t0 n : ℕ) (h8 : 8 ≤ t0) (h1 : t0 ≤ n) (h2 : (n : ℝ) ≤ 2 * t0) :
    Real.sqrt (Real.log (Real.log t0) / t0) ≤ 2 * Real.sqrt (Real.log (Real.log n) / n) := by
  have ht0r : (8 : ℝ) ≤ t0 := by exact_mod_cast h8
  have hnr : (t0 : ℝ) ≤ n := by exact_mod_cast h1
  have hl := (w4_loglog n (le_trans h8 h1)).1
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogt0 : 0 < Real.log t0 := Real.log_pos (by linarith)
  have a1 : Real.log (Real.log t0) ≤ Real.log (Real.log n) :=
    Real.log_le_log hlogt0 (Real.log_le_log (by linarith) hnr)
  have a2 : Real.log (Real.log t0) / t0 ≤ 4 * (Real.log (Real.log n) / n) := by
    rw [div_le_iff₀ (by linarith)]
    have e : 4 * (Real.log (Real.log n) / n) * t0 = Real.log (Real.log n) * (4 * t0 / n) := by
      field_simp
    rw [e]
    have : (1 : ℝ) ≤ 4 * (t0 : ℝ) / n := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  calc Real.sqrt (Real.log (Real.log t0) / t0) ≤ Real.sqrt (4 * (Real.log (Real.log n) / n)) :=
        Real.sqrt_le_sqrt a2
    _ = 2 * Real.sqrt (Real.log (Real.log n) / n) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma w5_final (Gy Gz a b : ℝ) (hy : 0 < Gy) (hz : 0 < Gz) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : Gz ≤ (1 + a) * Gy) (h2 : Gy ≤ (1 + b) * Gz) : |Gy / Gz - 1| ≤ a + b := by
  rw [abs_le]
  constructor
  · have : (1 - a) * Gz ≤ Gy := by
      by_cases h : a ≤ 1
      · have k1 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - a)
        have k2 : (1 - a) * ((1 + a) * Gy) = Gy - a ^ 2 * Gy := by ring
        have k3 := mul_nonneg (sq_nonneg a) hy.le
        linarith
      · push Not at h; nlinarith
    have : 1 - a ≤ Gy / Gz := by rw [le_div_iff₀ hz]; linarith
    linarith
  · have : Gy / Gz ≤ 1 + b := by rw [div_le_iff₀ hz]; linarith
    linarith

set_option maxHeartbeats 1600000 in
lemma w5_side {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (μ : Fin M → ℝ) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (hX : IsBOLD Fam θ0 w xs)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x)
    (hconv : ∀ x, Tendsto (fun n => (sampleCount xs n x : ℝ) / n) atTop (𝓝 (α x)))
    (C : ℝ) (hlil : ∀ᶠ n : ℕ in atTop, ∀ x,
      |sampleMean θ0 w xs n x - μ x| ≤ C * Real.sqrt (Real.log (Real.log n) / n))
    (y z : Fin M) (hy : y ≠ xstar) (hz : z ≠ xstar) (K : ℝ)
    (hgap : ∀ᶠ t0 : ℕ in atTop, ∀ t1 : ℕ, xs t0 = z → t0 < t1 →
      (∀ t, t0 < t → t < t1 → xs t ≠ z) →
      (t1 : ℝ) - t0 ≤ K * Real.sqrt (t0 * Real.log (Real.log t0))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      0 < (sampleMean θ0 w xs n y - sampleMean θ0 w xs n xstar) ^ 2 /
          ((s xstar : ℝ) / sampleCount xs n xstar + (s y : ℝ) / sampleCount xs n y) ∧
      (sampleMean θ0 w xs n z - sampleMean θ0 w xs n xstar) ^ 2 /
          ((s xstar : ℝ) / sampleCount xs n xstar + (s z : ℝ) / sampleCount xs n z) ≤
        (1 + D * Real.sqrt (Real.log (Real.log n) / n)) *
        ((sampleMean θ0 w xs n y - sampleMean θ0 w xs n xstar) ^ 2 /
          ((s xstar : ℝ) / sampleCount xs n xstar + (s y : ℝ) / sampleCount xs n y)) := by
  classical
  have hsp : ∀ x, (0 : ℝ) < s x := fun x =>
    lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))
  set δ : Fin M → ℝ := fun x => μ x - μ xstar with hδ
  have hδne : ∀ x, x ≠ xstar → δ x ≠ 0 := fun x hx => sub_ne_zero.2 (hxstar x hx).ne
  set Ly := 12 * (|δ y| + |δ y|) ^ 3 / δ y ^ 4 with hLy
  set Lz := 12 * (|δ z| + |δ z|) ^ 3 / δ z ^ 4 with hLz
  have hLy0 : 0 ≤ Ly := by positivity
  have hLz0 : 0 ≤ Lz := by positivity
  set L := Ly + Lz with hL
  have hL0 : 0 ≤ L := by positivity
  set C1 := |C| with hC1
  have hC10 : 0 ≤ C1 := abs_nonneg _
  set K1 := |K| with hK1
  have hK10 : 0 ≤ K1 := abs_nonneg _
  set c := min (α xstar) (α z) / 2 with hc
  have hc0 : 0 < c := by have := lt_min (hα xstar) (hα z); positivity
  set D0 := 4 * L * C1 + 2 * K1 / c with hD0
  have hD00 : 0 ≤ D0 := by positivity
  set hh : ℕ → ℝ := fun n => Real.sqrt (Real.log (Real.log n) / n) with hhdef
  have hh0 : ∀ n, 0 ≤ hh n := fun n => Real.sqrt_nonneg _
  have hT0 : ∀ a : ℝ, Tendsto (fun n => a * hh n) atTop (𝓝 0) := fun a => by
    have := w4_h_tendsto.const_mul a
    rw [mul_zero] at this; exact this
  have hδy : 0 < |δ y| / 2 := by have := abs_pos.2 (hδne y hy); positivity
  have hδz : 0 < |δ z| / 2 := by have := abs_pos.2 (hδne z hz); positivity
  have hev : ∀ᶠ t : ℕ in atTop,
      (∀ x, α x / 2 * t ≤ (sampleCount xs t x : ℝ)) ∧ (∀ x, 0 < sampleCount xs t x) ∧
      (∀ x, |sampleMean θ0 w xs t x - μ x| ≤ C * hh t) ∧
      (∀ x, x ≠ xstar → 2 * C1 * hh t < μ xstar - μ x) ∧
      (4 * C1 * hh t < |δ y| / 2) ∧ (4 * C1 * hh t < |δ z| / 2) ∧
      (K1 * hh t < 1 / 2) ∧ (D0 * hh t < 1 / 5) ∧ 8 ≤ t ∧
      (∀ t1 : ℕ, xs t = z → t < t1 → (∀ t', t < t' → t' < t1 → xs t' ≠ z) →
        (t1 : ℝ) - t ≤ K * Real.sqrt (t * Real.log (Real.log t))) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ (Filter.Eventually.and hlil
      (Filter.Eventually.and ?_ (Filter.Eventually.and ((hT0 _).eventually (gt_mem_nhds hδy))
      (Filter.Eventually.and ((hT0 _).eventually (gt_mem_nhds hδz))
      (Filter.Eventually.and ((hT0 _).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
      (Filter.Eventually.and ((hT0 _).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5)))
      (Filter.Eventually.and (eventually_ge_atTop 8) hgap))))))))
    · refine Filter.eventually_all.2 (fun x => ?_)
      have h1 := (hconv x).eventually (lt_mem_nhds (show α x / 2 < α x by linarith [hα x]))
      filter_upwards [h1, eventually_ge_atTop 1] with t ht ht1
      have htp : (0 : ℝ) < t := by exact_mod_cast ht1
      have := mul_le_mul_of_nonneg_right ht.le htp.le
      rwa [div_mul_cancel₀ _ htp.ne'] at this
    · refine Filter.eventually_all.2 (fun x => ?_)
      have h1 := (hconv x).eventually (lt_mem_nhds (hα x))
      filter_upwards [h1, eventually_ge_atTop 1] with t ht ht1
      have htp : (0 : ℝ) < t := by exact_mod_cast ht1
      have : (0 : ℝ) < sampleCount xs t x := by
        have := mul_pos ht htp
        rwa [div_mul_cancel₀ _ htp.ne'] at this
      exact_mod_cast this
    · refine Filter.eventually_all.2 (fun x => ?_)
      by_cases hx : x = xstar
      · exact Filter.Eventually.of_forall (fun t h => absurd hx h)
      · have hpos : 0 < μ xstar - μ x := by linarith [hxstar x hx]
        filter_upwards [(hT0 (2 * C1)).eventually (gt_mem_nhds hpos)] with t ht _
        simpa [mul_assoc] using ht
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  refine ⟨4 * D0, by positivity, ?_⟩
  have hNev : ∀ᶠ n : ℕ in atTop, 2 * (sampleCount xs T z : ℝ) / α z < n :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [eventually_ge_atTop T, hNev] with n hn hn2
  obtain ⟨hn1, hn2', hn3, hn4, hn5, hn6, -, hn8, hn9, -⟩ := hT n hn
  -- last sample of z before n
  have hlt : sampleCount xs T z < sampleCount xs (T + (n - T)) z := by
    rw [Nat.add_sub_cancel' hn]
    have a1 := hn1 z
    have a2 : (sampleCount xs T z : ℝ) < α z / 2 * n := by
      rw [div_lt_iff₀ (hα z)] at hn2; linarith only [hn2]
    exact_mod_cast a2.trans_le a1
  obtain ⟨t0, h1, h2, h3, h4⟩ := w5_last xs z T (n - T) hlt
  rw [Nat.add_sub_cancel' hn] at h2 h4
  obtain ⟨g1, g2, g3, g4, -, -, g7, -, g9, g10⟩ := hT t0 h1
  have ht0r : (8 : ℝ) ≤ t0 := by exact_mod_cast g9
  have htn : (t0 : ℝ) < n := by exact_mod_cast h2
  have hgap0 := g10 n h3 h2 h4
  have hS : Real.sqrt (t0 * Real.log (Real.log t0)) = hh t0 * t0 := by
    have hl := (w4_loglog t0 g9).1
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [hhdef]
    rw [show (t0 : ℝ) * Real.log (Real.log t0) = Real.log (Real.log t0) / t0 * t0 ^ 2 by
      field_simp, Real.sqrt_mul (div_nonneg (by linarith) (by linarith)), Real.sqrt_sq (by linarith)]
  rw [hS] at hgap0
  have hm1 : (n : ℝ) - t0 ≤ K1 * hh t0 * t0 := by
    have : K * (hh t0 * t0) ≤ K1 * (hh t0 * t0) :=
      mul_le_mul_of_nonneg_right (le_abs_self K) (by have := hh0 t0; positivity)
    linarith only [hgap0, this, show K1 * (hh t0 * t0) = K1 * hh t0 * t0 by ring]
  have hm2 : (n : ℝ) ≤ 2 * t0 := by
    have : K1 * hh t0 * t0 ≤ 1 / 2 * t0 := mul_le_mul_of_nonneg_right g7.le (by linarith only [ht0r])
    linarith only [hm1, this, ht0r]
  have hhm := w5_hmono2 t0 n g9 h2.le hm2
  -- leader at t0 and n
  have hC : ∀ t, C * hh t ≤ C1 * hh t := fun t => mul_le_mul_of_nonneg_right (le_abs_self C) (hh0 t)
  have hlead0 : argmaxSet (sampleMean θ0 w xs t0) = {xstar} := by
    refine w4_argmax _ xstar (fun x hx => ?_)
    have a1 := g3 x; have a2 := g3 xstar; have a3 := g4 x hx
    rw [abs_le] at a1 a2
    linarith only [a1.2, a2.1, a3, hC t0]
  -- closeness of the gaps
  set e := 4 * C1 * hh n with he
  have hd : ∀ x, ∀ t, (∀ x, |sampleMean θ0 w xs t x - μ x| ≤ C * hh t) → C1 * hh t ≤ 2 * C1 * hh n →
      |(sampleMean θ0 w xs t x - sampleMean θ0 w xs t xstar) - δ x| ≤ e := by
    intro x t hl hb
    have a1 := hl x; have a2 := hl xstar
    simp only [hδ, he]
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hC t, hb]
  have hb0 : C1 * hh t0 ≤ 2 * C1 * hh n := by
    have := mul_le_mul_of_nonneg_left hhm hC10; linarith only [this]
  have hbn : C1 * hh n ≤ 2 * C1 * hh n := by
    have := mul_nonneg hC10 (hh0 n); linarith only [this]
  have he0 : 0 ≤ e := by have := hh0 n; positivity
  have hrat : ∀ x, x ≠ xstar → 4 * C1 * hh n < |δ x| / 2 → (12 * (|δ x| + |δ x|) ^ 3 / δ x ^ 4) ≤ L →
      |(sampleMean θ0 w xs n x - sampleMean θ0 w xs n xstar) ^ 2 /
        (sampleMean θ0 w xs t0 x - sampleMean θ0 w xs t0 xstar) ^ 2 - 1| ≤ L * e := by
    intro x hx hsm hLx
    have hw := w4_ratio (δ x) (δ x) _ _ e (hδne x hx) he0 hsm.le (hd x n hn3 hbn) (hd x t0 g3 hb0)
    rw [div_self (pow_ne_zero 2 (hδne x hx))] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right hLx he0)
  have hz' := hrat z hz hn6 (by simp only [hL]; linarith only [hLy0])
  have hy' := hrat y hy hn5 (by simp only [hL]; linarith only [hLz0])
  -- sample sizes
  have hNmono : ∀ x, (sampleCount xs t0 x : ℝ) ≤ sampleCount xs n x := fun x => by
    exact_mod_cast w5_mono xs x h2.le
  have hNadd : ∀ x, (sampleCount xs n x : ℝ) ≤ sampleCount xs t0 x + (n - t0) := by
    intro x
    have := w5_cnt_le_add xs x t0 (n - t0)
    rw [Nat.add_sub_cancel' h2.le] at this
    have h' : ((n - t0 : ℕ) : ℝ) = (n : ℝ) - t0 := by rw [Nat.cast_sub h2.le]
    rw [← h']; exact_mod_cast this
  have hNpos0 : ∀ x, (0 : ℝ) < sampleCount xs t0 x := fun x => by exact_mod_cast g2 x
  have hNposn : ∀ x, (0 : ℝ) < sampleCount xs n x := fun x => by exact_mod_cast hn2' x
  have hct : 0 < c * t0 := by positivity
  have hcN : ∀ x, x = xstar ∨ x = z → c * t0 ≤ sampleCount xs t0 x := by
    intro x hx
    have a1 := g1 x
    have : c ≤ α x / 2 := by
      rcases hx with h | h
      · rw [h]; simp only [hc]; linarith only [min_le_left (α xstar) (α z)]
      · rw [h]; simp only [hc]; linarith only [min_le_right (α xstar) (α z)]
    have := mul_le_mul_of_nonneg_right this (by linarith only [ht0r] : (0 : ℝ) ≤ t0)
    linarith only [a1, this]
  set q := 2 * K1 * hh n / c with hq
  have hq0 : 0 ≤ q := by have := hh0 n; positivity
  have hmq : ((n : ℝ) - t0) / (c * t0) ≤ q := by
    rw [div_le_iff₀ hct]
    have k1 : K1 * hh t0 * t0 ≤ K1 * (2 * hh n) * t0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhm hK10) (by linarith only [ht0r])
    have k2 : q * (c * t0) = 2 * K1 * hh n * t0 := by simp only [hq]; field_simp
    linarith only [hm1, k1, k2]
  have hAz' : (s xstar : ℝ) / sampleCount xs t0 xstar + (s z : ℝ) / sampleCount xs t0 z ≤
      (1 + q) * ((s xstar : ℝ) / sampleCount xs n xstar + (s z : ℝ) / sampleCount xs n z) := by
    have k1 := w5_term (s xstar) _ _ ((n : ℝ) - t0) (c * t0) (hsp xstar).le hct
      (hcN xstar (Or.inl rfl)) (hNmono xstar) (hNadd xstar)
    have k2 := w5_term (s z) _ _ ((n : ℝ) - t0) (c * t0) (hsp z).le hct
      (hcN z (Or.inr rfl)) (hNmono z) (hNadd z)
    have hA : 0 ≤ (s xstar : ℝ) / sampleCount xs n xstar + (s z : ℝ) / sampleCount xs n z := by
      have := hsp xstar; have := hsp z; have := hNposn xstar; have := hNposn z; positivity
    have k3 := mul_le_mul_of_nonneg_right hmq hA
    have k4 : ((n : ℝ) - t0) / (c * t0) * ((s xstar : ℝ) / sampleCount xs n xstar) +
        ((n : ℝ) - t0) / (c * t0) * ((s z : ℝ) / sampleCount xs n z) =
        ((n : ℝ) - t0) / (c * t0) * ((s xstar : ℝ) / sampleCount xs n xstar +
          (s z : ℝ) / sampleCount xs n z) := by ring
    linarith only [k1, k2, k3, k4]
  have hAmono : ∀ x, (s xstar : ℝ) / sampleCount xs n xstar + (s x : ℝ) / sampleCount xs n x ≤
      (s xstar : ℝ) / sampleCount xs t0 xstar + (s x : ℝ) / sampleCount xs t0 x := by
    intro x
    exact add_le_add (div_le_div_of_nonneg_left (hsp xstar).le (hNpos0 xstar) (hNmono xstar))
      (div_le_div_of_nonneg_left (hsp x).le (hNpos0 x) (hNmono x))
  have hApos : ∀ x, 0 < (s xstar : ℝ) / sampleCount xs n xstar + (s x : ℝ) / sampleCount xs n x := by
    intro x; have := hsp xstar; have := hsp x; have := hNposn xstar; have := hNposn x; positivity
  have hdne0 : ∀ x, x ≠ xstar → sampleMean θ0 w xs t0 x - sampleMean θ0 w xs t0 xstar ≠ 0 := by
    intro x hx
    have a1 := g3 x; have a2 := g3 xstar; have a3 := g4 x hx
    rw [abs_le] at a1 a2
    have : sampleMean θ0 w xs t0 x < sampleMean θ0 w xs t0 xstar := by
      linarith only [a1.2, a2.1, a3, hC t0]
    exact sub_ne_zero.2 this.ne
  have hdnen : sampleMean θ0 w xs n y - sampleMean θ0 w xs n xstar ≠ 0 := by
    have a1 := hn3 y; have a2 := hn3 xstar; have a3 := hn4 y hy
    rw [abs_le] at a1 a2
    have : sampleMean θ0 w xs n y < sampleMean θ0 w xs n xstar := by
      linarith only [a1.2, a2.1, a3, hC n]
    exact sub_ne_zero.2 this.ne
  have harg := w5_argmin Fam s hs hFam _ _ g2 xstar hlead0 z (h3 ▸ hX t0) hz y hy
  have hLeq : L * e + q ≤ 1 / 5 := by
    have : L * e + q = D0 * hh n := by simp only [he, hq, hD0]; field_simp
    rw [this]; exact hn8.le
  have hcore := w5_core _ _ _ _ _ _ _ _ (L * e) q (hApos z) (hApos y) (hAmono z) hAz' (hAmono y)
    (hdne0 z hz) (hdne0 y hy) harg hz' hy' hq0 (mul_nonneg hL0 he0) hLeq
  refine ⟨div_pos (by positivity) (hApos y), hcore.trans (le_of_eq ?_)⟩
  congr 1
  simp only [he, hq, hD0]
  field_simp
  ring

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution
    {M : ℕ} (hM : 2 < M) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (θ0 : Fin M → ℝ) (X : ℕ → Ω → Fin M)
    (hX : ∀ ω, IsBOLD Fam θ0 (fun x k => W x k ω) (fun n => X n ω)) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
      |((sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n y -
              sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n xstar) ^ 2 /
            ((s xstar : ℝ) / sampleCount (fun m => X m ω) n xstar +
              (s y : ℝ) / sampleCount (fun m => X m ω) n y)) /
          ((sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n z -
              sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n xstar) ^ 2 /
            ((s xstar : ℝ) / sampleCount (fun m => X m ω) n xstar +
              (s z : ℝ) / sampleCount (fun m => X m ω) n z)) - 1|
        ≤ C * Real.sqrt (Real.log (Real.log n) / n) := by
  obtain ⟨α, hα, -, -, -, hconv⟩ := bold_learns_normal_optimal_allocation hM P Fam s hs hFam μ hμ
    xstar hxstar W hW θ0 X hX
  have hlil := bold_sampleMean_lil_rate_gaussian hM P Fam s hs hFam μ hμ W hW θ0 X hX
  have hgap := bold_suboptimal_gap_lil_gaussian hM P Fam s hs hFam μ hμ xstar hxstar W hW θ0 X hX
  filter_upwards [hconv, hlil, hgap] with ω h1 h2 h3
  obtain ⟨C, hC⟩ := h2
  set xs := fun m => X m ω
  set w := fun x k => W x k ω
  set g : Fin M → ℕ → ℝ := fun x n => (sampleMean θ0 w xs n x - sampleMean θ0 w xs n xstar) ^ 2 /
    ((s xstar : ℝ) / sampleCount xs n xstar + (s x : ℝ) / sampleCount xs n x) with hg
  have hside : ∀ a b : Fin M, ∃ D : ℝ, 0 ≤ D ∧ (a ≠ xstar → b ≠ xstar → ∀ᶠ n : ℕ in atTop,
      0 < g b n ∧ g a n ≤ (1 + D * Real.sqrt (Real.log (Real.log n) / n)) * g b n) := by
    intro a b
    by_cases ha : a = xstar
    · exact ⟨0, le_rfl, fun h => absurd ha h⟩
    by_cases hb : b = xstar
    · exact ⟨0, le_rfl, fun _ h => absurd hb h⟩
    obtain ⟨K, hK⟩ := h3 a ha
    obtain ⟨D, hD0, hD⟩ := w5_side Fam s hs hFam μ xstar hxstar θ0 w xs (hX ω) α hα h1 C hC b a hb ha K hK
    exact ⟨D, hD0, fun _ _ => hD⟩
  choose D hD0 hD using hside
  refine ⟨2 * ∑ a, ∑ b, D a b, ?_⟩
  have hDle : ∀ a b, D a b ≤ ∑ a, ∑ b, D a b := by
    intro a b
    calc D a b ≤ ∑ b, D a b :=
          Finset.single_le_sum (f := fun b => D a b) (fun b _ => hD0 a b) (Finset.mem_univ b)
      _ ≤ ∑ a, ∑ b, D a b :=
          Finset.single_le_sum (f := fun a => ∑ b, D a b)
            (fun a _ => Finset.sum_nonneg (fun b _ => hD0 a b)) (Finset.mem_univ a)
  have hall : ∀ᶠ n : ℕ in atTop, ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
      (0 < g y n ∧ g z n ≤ (1 + D z y * Real.sqrt (Real.log (Real.log n) / n)) * g y n) ∧
      (0 < g z n ∧ g y n ≤ (1 + D y z * Real.sqrt (Real.log (Real.log n) / n)) * g z n) := by
    refine Filter.eventually_all.2 (fun y => Filter.eventually_all.2 (fun z => ?_))
    by_cases hy : y = xstar
    · exact Filter.Eventually.of_forall (fun n h => absurd hy h)
    by_cases hz : z = xstar
    · exact Filter.Eventually.of_forall (fun n _ h => absurd hz h)
    filter_upwards [hD z y hz hy, hD y z hy hz] with n a1 a2 _ _ using ⟨a1, a2⟩
  filter_upwards [hall] with n hn y z hy hz
  obtain ⟨⟨p1, q1⟩, ⟨p2, q2⟩⟩ := hn y z hy hz
  have hh0 : 0 ≤ Real.sqrt (Real.log (Real.log n) / n) := Real.sqrt_nonneg _
  have hf := w5_final (g y n) (g z n) _ _ p1 p2 (mul_nonneg (hD0 z y) hh0) (mul_nonneg (hD0 y z) hh0)
    q1 q2
  refine hf.trans ?_
  have k1 := mul_le_mul_of_nonneg_right (hDle z y) hh0
  have k2 := mul_le_mul_of_nonneg_right (hDle y z) hh0
  linarith only [k1, k2]


