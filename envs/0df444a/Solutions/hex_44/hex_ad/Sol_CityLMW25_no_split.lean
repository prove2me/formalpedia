-- Prove2me | solution 1 for CityLMW25.no_split
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:00:40.46329+00:00
-- url     : https://prove2.me/submissions/d07bc2b4-62e4-4374-a53c-f692465d1693

import Mathlib
import Definitions.hex_cd.hex_fe.Def_CityLMW25
import Theorems.hex_54.hex_f9.Thm_CityLMW25_pk_locality
import Theorems.hex_62.hex_97.Thm_CityLMW25_key_size


namespace CityLMW25

open Real

lemma log_three_gt : (1.09 : ℝ) < log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 := Real.exp_one_lt_d9
  have h2 : exp (0.09 : ℝ) ≤ 1 / 0.91 := by
    have := Real.add_one_le_exp (-0.09 : ℝ)
    rw [Real.exp_neg] at this
    rw [le_div_iff₀ (by norm_num)]
    have hp := Real.exp_pos (0.09 : ℝ)
    have : (0.91 : ℝ) ≤ (exp 0.09)⁻¹ := by linarith
    calc exp 0.09 * 0.91 ≤ exp 0.09 * (exp 0.09)⁻¹ := by gcongr
      _ = 1 := by field_simp
  have e : exp (1.09 : ℝ) = exp 1 * exp 0.09 := by rw [← Real.exp_add]; norm_num
  rw [e]
  calc exp 1 * exp 0.09 ≤ 2.7182818286 * (1 / 0.91) := by
        gcongr
    _ < 3 := by norm_num

lemma log_three_lt : log 3 < (1.1 : ℝ) := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.1 by norm_num)
  have e : exp (1.1 : ℝ) = exp 1 * exp 0.1 := by rw [← Real.exp_add]; norm_num
  rw [e]
  calc (3 : ℝ) < 2.7182818283 * (1 + 0.1 + 0.1 ^ 2 / 2) := by norm_num
    _ ≤ exp 1 * exp 0.1 := by gcongr

/-- Gibbs' inequality for the binary entropy against a sub-probability `(a, b)`. -/
lemma binEntropy_le_gibbs {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b ≤ 1) : binEntropy p ≤ -p * log a - (1 - p) * log b := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have key : ∀ x c : ℝ, 0 ≤ x → 0 < c → negMulLog x ≤ -x * log c + (c - x) := by
    intro x c hx hc
    rcases hx.lt_or_eq with hx | rfl
    · rw [negMulLog]
      have := Real.log_le_sub_one_of_pos (show 0 < c / x by positivity)
      rw [Real.log_div hc.ne' hx.ne'] at this
      have h2 : x * (log c - log x) ≤ x * (c / x - 1) := mul_le_mul_of_nonneg_left this hx.le
      have h3 : x * (c / x) = c := by field_simp
      rw [mul_sub, mul_sub, h3, mul_one] at h2
      linarith
    · simp; linarith
  have h1 := key p a hp0 ha
  have h2 := key (1 - p) b (by linarith) hb
  linarith

lemma hb_le_of_le_two_fifths {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 2 / 5) : hb p ≤ 99 / 100 := by
  have hl2 := Real.log_two_gt_d9
  have g := binEntropy_le_gibbs hp0 (by linarith) (show (0:ℝ) < 1/3 by norm_num)
    (show (0:ℝ) < 2/3 by norm_num) (by norm_num)
  have e1 : log (1 / 3 : ℝ) = - log 3 := by rw [one_div, Real.log_inv]
  have e2 : log (2 / 3 : ℝ) = log 2 - log 3 := Real.log_div (by norm_num) (by norm_num)
  rw [e1, e2] at g
  have h3 := log_three_lt
  unfold hb
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma hb_three_tenths : hb (1 / 10 + 1 / 5) ≤ 9 / 10 := by
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have g := binEntropy_le_gibbs (p := 1 / 10 + 1 / 5) (by norm_num) (by norm_num)
    (show (0:ℝ) < 1/4 by norm_num) (show (0:ℝ) < 3/4 by norm_num) (by norm_num)
  have e1 : log (1 / 4 : ℝ) = - (2 * log 2) := by
    rw [one_div, Real.log_inv, show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have e2 : log (3 / 4 : ℝ) = log 3 - 2 * log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [e1, e2] at g
  have h3 := log_three_gt
  unfold hb
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Statistical distance basics -/

lemma pmass_nonneg {Ω α : Type*} [Fintype Ω] (X : Ω → α) (a : α) : 0 ≤ pmass X a := by
  unfold pmass prob; positivity

lemma sum_pmass_le_one {Ω α : Type*} [Fintype Ω] [Fintype α] (X : Ω → α) :
    ∑ a, pmass X a ≤ 1 := by
  classical
  unfold pmass prob
  rw [← Finset.sum_div]
  have : (∑ a, ((Finset.univ.filter fun ω => X ω = a).card : ℝ)) = Fintype.card Ω := by
    rw [← Nat.cast_sum]
    congr 1
    symm
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := X) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [this]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · rw [h]; simp
  · rw [div_self (by exact_mod_cast h.ne')]

lemma sd_nonneg {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype α]
    (X : Ω₁ → α) (Y : Ω₂ → α) : 0 ≤ sd X Y := by
  unfold sd; positivity

lemma sd_le_one {Ω₁ Ω₂ α : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype α]
    (X : Ω₁ → α) (Y : Ω₂ → α) : sd X Y ≤ 1 := by
  unfold sd
  have h : ∑ a, |pmass X a - pmass Y a| ≤ ∑ a, (pmass X a + pmass Y a) := by
    apply Finset.sum_le_sum; intro a _
    rw [abs_le]; constructor <;> linarith [pmass_nonneg X a, pmass_nonneg Y a]
  rw [Finset.sum_add_distrib] at h
  linarith [sum_pmass_le_one X, sum_pmass_le_one Y]

end CityLMW25

namespace CityLMW25

theorem no_split' {N M ℓ : ℕ} (S : SplitScheme N M ℓ) {Bq : ℕ} (hN : 1 ≤ N) (hℓ : 20 * ℓ ≤ N)
    (hc : S.Correct (1 / 10)) (hs : S.SKSecure Bq (1 / 200)) :
    (Bq : ℝ) ≤ 200 * Real.logb 2 (Fintype.card S.Kq) := by
  have hex : ∃ db i₀ i₁, 1 / 5 < S.pkDist db i₀ i₁ := by
    by_contra hne
    push_neg at hne
    have := pk_locality S (by norm_num) (by norm_num) (by norm_num) hc hne
    have hh := hb_three_tenths
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hℓ' : (20 : ℝ) * ℓ ≤ N := by exact_mod_cast hℓ
    nlinarith
  obtain ⟨db, i₀, i₁, hΔ⟩ := hex
  have key := key_size S hs db i₀ i₁
  have hΔ1 := sd_le_one (S.pkView db i₀) (S.pkView db i₁)
  have hp := hb_le_of_le_two_fifths (p := (1 - S.pkDist db i₀ i₁) / 2)
    (by unfold SplitScheme.pkDist at *; linarith) (by linarith)
  have hB : (0 : ℝ) ≤ Bq := Nat.cast_nonneg _
  nlinarith

end CityLMW25
open CityLMW25 in
theorem solution {N M ℓ : ℕ} (S : SplitScheme N M ℓ) {Bq : ℕ} (hN : 1 ≤ N) (hℓ : 20 * ℓ ≤ N)
    (hc : S.Correct (1 / 10)) (hs : S.SKSecure Bq (1 / 200)) :
    (Bq : ℝ) ≤ 200 * Real.logb 2 (Fintype.card S.Kq) := by
  apply CityLMW25.no_split' <;> assumption
