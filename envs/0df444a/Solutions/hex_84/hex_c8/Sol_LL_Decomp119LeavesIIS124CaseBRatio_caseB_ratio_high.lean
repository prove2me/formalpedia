-- Prove2me | solution 1 for LL_Decomp119LeavesIIS124CaseBRatio.caseB_ratio_high
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-11T23:36:54.123057+00:00
-- url     : https://prove2.me/submissions/5745ec57-ed3b-4336-b50a-806a380b085a

import Mathlib
import Definitions.hex_9f.hex_f4.Def_LL_Decomp119LeavesIIS124CaseBRatio_U
import Definitions.hex_25.hex_38.Def_LL_Decomp119LeavesIIS124CaseBRatio_V
import Definitions.hex_76.hex_0e.Def_LL_Decomp119LeavesIIS124CaseBRatio_frakF
import Definitions.hex_6b.hex_a1.Def_LL_Decomp119LeavesIIS124CaseBRatio_caseBDisplay
import Theorems.hex_ad.hex_10.Thm_LL_JSConstants_euler_lt_057722

open Real

namespace CBT

noncomputable def F (eg l : ℝ) : ℝ := eg * l + 2.50637 / l

/-- t = log a = (log x)/3; L2 L3 L5 = log 2, log 3, log 5; eg = exp γ. -/
noncomputable def Ktot (t L2 L3 L5 eg : ℝ) : ℝ :=
  sqrt 3 * sqrt (F eg (log (t - (L2 + L3)))) *
      sqrt ((t + ((L2 + L3) / 2 - (5 * L2 + 3 * L5) - 2) +
          (t - L2) * log ((t + ((L2 + L3) / 2 - (2 * L2 + L3 + 3 * L5))) / (3 * L2 + 2 - L3))) *
        (0.60428 * (t + ((L2 + L3) / 2 - (3 * L2 + 3 * L5) - 2)) + 2 * 0.1281)) +
    2 * 1.93768 / 3 * (sqrt (3 / 8) * ((t + (2 * L2 - L3 + 2)) ^ ((3 : ℝ) / 2) - (t - (L2 + L3)) ^ ((3 : ℝ) / 2)) +
      0.000875 * (t + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2)) ^ ((3 : ℝ) / 2)) +
    (1.93768 * 0.70712 * (sqrt (t - L3) + sqrt (1 / (t - L3))) + 3.9086) * sqrt 3 +
    1.93768 * sqrt (2 * F eg (log (t - (L2 + L3)))) *
      sqrt ((t + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2)) / (3 * L2 + 2 - L3)) / sqrt (500 * sqrt 6)

lemma sqrt_le_of {z s : ℝ} (hs : 0 ≤ s) (h : z ≤ s ^ 2) : sqrt z ≤ s := by
  rw [show s = sqrt (s ^ 2) by rw [sqrt_sq hs]]; exact sqrt_le_sqrt h

lemma le_sqrt_of {z s : ℝ} (h : s ^ 2 ≤ z) : s ≤ sqrt z := Real.le_sqrt_of_sq_le h

lemma log_le_tangent {r c : ℝ} (hc : 0 < c) (hr : 0 < r) : log r ≤ log c + (r - c) / c := by
  have := Real.log_le_sub_one_of_pos (div_pos hr hc)
  rw [Real.log_div hr.ne' hc.ne'] at this
  have : (r / c - 1) = (r - c) / c := by field_simp
  linarith

lemma rpow32 {z : ℝ} (hz : 0 ≤ z) : z ^ ((3 : ℝ) / 2) = z * sqrt z := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hz (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

/-- s^3 - r^3 bound: s^2 = r^2 + d. -/
lemma cube_diff {s r d σh ml sl rl : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) (hd : 0 ≤ d)
    (hsd : s ^ 2 = r ^ 2 + d) (hσ : s + r ≤ σh) (hsl : 0 < sl) (hrl : 0 < rl) (hsl' : sl ≤ s) (hrl' : rl ≤ r)
    (hml : ml ≤ sl * rl / (sl + rl)) :
    s * s ^ 2 - r * r ^ 2 ≤ d * (σh - ml) := by
  have hpos : 0 < s + r := by linarith
  -- s^3 - r^3 = d * (s + r - s r/(s+r))
  have key : s * s ^ 2 - r * r ^ 2 = d * (s + r - s * r / (s + r)) := by
    field_simp
    nlinarith [hsd]
  have h2 : sl * rl / (sl + rl) ≤ s * r / (s + r) := by
    rw [div_le_div_iff₀ (by linarith) hpos]
    nlinarith [mul_nonneg (mul_nonneg hsl.le (sub_nonneg.2 hrl')) (by linarith : (0:ℝ) ≤ s),
      mul_nonneg (mul_nonneg hrl.le (sub_nonneg.2 hsl')) hr]
  rw [key]
  apply mul_le_mul_of_nonneg_left _ hd
  linarith


lemma log_upper_num {ph lh : ℝ} (i j k : ℕ) (c : ℝ) (hc : c = (2 : ℝ) ^ i * 3 ^ j * 5 ^ k)
    (hnum : i * 0.6931471808 + j * 1.0986122888 + k * 1.6094379126 + (ph - c) / c ≤ lh) :
    ∀ p : ℝ, 0 < p → p ≤ ph → log p ≤ lh := by
  intro p hp hph
  have hc0 : 0 < c := by rw [hc]; positivity
  have h1 := log_le_tangent hc0 hp
  have h2 : log c ≤ i * 0.6931471808 + j * 1.0986122888 + k * 1.6094379126 := by
    rw [hc, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    have := Real.log_two_lt_d9; have := Real.log_three_lt_d9; have := Real.log_five_lt_d9
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have h3 : (p - c) / c ≤ (ph - c) / c := div_le_div_of_nonneg_right (by linarith) hc0.le
  linarith

lemma exp_two_le : Real.exp 2 ≤ 7.39 := by
  have := Real.exp_one_lt_d9
  have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]; nlinarith [Real.exp_pos 1]


section
variable (t L2 L3 L5 eg ta tb lh mh : ℝ)

lemma Fbound (hL2 : 0.6931471803 < L2) (hL3 : 1.0986122885 < L3) (hL2h : L2 < 0.7) (hL3h : L3 < 1.1) (hegl : 0 ≤ eg) (hegh : eg ≤ 1.7811)
    (ht : 19 ≤ t) (hth : t ≤ tb)
    (hl : ∀ p : ℝ, 0 < p → p ≤ tb - 1.7917594688 → log p ≤ lh) :
    0 ≤ F eg (log (t - (L2 + L3))) ∧ F eg (log (t - (L2 + L3))) ≤ 1.7811 * lh + 2.50637 / lh ∧ 2 ≤ lh := by
  set p := t - (L2 + L3) with hpdef
  have hp0 : 17 < p := by linarith
  have hℓh : log p ≤ lh := hl p (by linarith) (by linarith)
  have hℓ2 : 2 ≤ log p := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [exp_two_le]
  clear_value p
  set ℓ := log p
  clear_value ℓ
  refine ⟨by unfold F; positivity, ?_, by linarith⟩
  unfold F
  have h1 : eg * ℓ ≤ 1.7811 * ℓ := mul_le_mul_of_nonneg_right hegh (by linarith)
  have hℓ0 : ℓ ≠ 0 := by linarith
  have hlh0 : lh ≠ 0 := by linarith
  have h2 : 2.50637 / ℓ - 2.50637 / lh = 2.50637 * (lh - ℓ) / (ℓ * lh) := by
    rw [div_sub_div _ _ hℓ0 hlh0]; ring
  have h3 : 2.50637 * (lh - ℓ) / (ℓ * lh) ≤ 2.50637 * (lh - ℓ) / 4 := by
    have e1 : 0 ≤ 2.50637 * (lh - ℓ) := mul_nonneg (by norm_num) (by linarith)
    have e2 : (4 : ℝ) ≤ ℓ * lh := by
      have := mul_le_mul hℓ2 (hℓ2.trans hℓh) (by norm_num) (by linarith); linarith
    exact div_le_div_of_nonneg_left e1 (by norm_num) e2
  linarith

lemma T1 (s1 : ℝ) (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (hegl : 0 ≤ eg) (hegh : eg ≤ 1.7811)
    (ht : 19 ≤ t) (hth : t ≤ tb)
    (hl : ∀ p : ℝ, 0 < p → p ≤ tb - 1.7917594688 → log p ≤ lh)
    (hm : ∀ z : ℝ, 0 < z → z ≤ (tb - 6.417108) / 2.980829252 → log z ≤ mh) (hmh : 0 ≤ mh)
    (hs1n : 0 ≤ s1)
    (hs1 : 3 * (1.7811 * lh + 2.50637 / lh) * (tb - 9.39816 + (tb - 0.6931471803) * mh) *
      (0.60428 * (tb - 8.011775) + 2 * 0.1281) ≤ s1 ^ 2) :
    sqrt 3 * sqrt (F eg (log (t - (L2 + L3)))) *
      sqrt ((t + ((L2 + L3) / 2 - (5 * L2 + 3 * L5) - 2) +
          (t - L2) * log ((t + ((L2 + L3) / 2 - (2 * L2 + L3 + 3 * L5))) / (3 * L2 + 2 - L3))) *
        (0.60428 * (t + ((L2 + L3) / 2 - (3 * L2 + 3 * L5) - 2)) + 2 * 0.1281)) ≤ s1 := by
  obtain ⟨hF0, hFh, hlh2⟩ := Fbound t L2 L3 eg tb lh hL2.1 hL3.1 (by linarith [hL2.2]) (by linarith [hL3.2]) hegl hegh ht hth hl
  obtain ⟨hL2l, hL2h⟩ := hL2; obtain ⟨hL3l, hL3h⟩ := hL3; obtain ⟨hL5l, hL5h⟩ := hL5
  set Fv := F eg (log (t - (L2 + L3)))
  clear_value Fv
  set q := t + ((L2 + L3) / 2 - (2 * L2 + L3 + 3 * L5)) with hqdef
  set L83 := 3 * L2 + 2 - L3 with hL83
  have hL83p : 2.980829252 ≤ L83 := by linarith
  have hq0 : 12 ≤ q := by linarith
  have hqh : q ≤ tb - 6.417108 := by linarith
  clear_value q L83
  have hratio : q / L83 ≤ (tb - 6.417108) / 2.980829252 := by
    calc q / L83 ≤ (tb - 6.417108) / L83 := div_le_div_of_nonneg_right hqh (by linarith)
      _ ≤ (tb - 6.417108) / 2.980829252 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hL83p
  have hratio1 : 1 ≤ q / L83 := by rw [le_div_iff₀ (by linarith)]; linarith
  have hmh2 : log (q / L83) ≤ mh := hm _ (by linarith) hratio
  have hmh0 : 0 ≤ log (q / L83) := Real.log_nonneg hratio1
  set lq := log (q / L83)
  clear_value lq
  set A := t + ((L2 + L3) / 2 - (5 * L2 + 3 * L5) - 2) + (t - L2) * lq with hAdef
  set B := 0.60428 * (t + ((L2 + L3) / 2 - (3 * L2 + 3 * L5) - 2)) + 2 * 0.1281 with hBdef
  have e0 : 0 ≤ (t - L2) * lq := mul_nonneg (by linarith) hmh0
  have e1 : (t - L2) * lq ≤ (tb - 0.6931471803) * mh := mul_le_mul (by linarith) hmh2 hmh0 (by linarith)
  have hA0 : 0 ≤ A := by rw [hAdef]; linarith
  have hAh : A ≤ tb - 9.39816 + (tb - 0.6931471803) * mh := by rw [hAdef]; linarith
  have hB0 : 0 ≤ B := by rw [hBdef]; linarith
  have hBh : B ≤ 0.60428 * (tb - 8.011775) + 2 * 0.1281 := by rw [hBdef]; linarith
  clear_value A B
  rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
  apply sqrt_le_of hs1n
  refine le_trans ?_ hs1
  have hAB : A * B ≤ (tb - 9.39816 + (tb - 0.6931471803) * mh) * (0.60428 * (tb - 8.011775) + 2 * 0.1281) :=
    mul_le_mul hAh hBh hB0 (by linarith)
  have hFn : 0 ≤ 1.7811 * lh + 2.50637 / lh := by
    have : 0 ≤ 2.50637 / lh := div_nonneg (by norm_num) (by linarith)
    linarith
  have := mul_le_mul hFh hAB (by positivity) hFn
  calc 3 * Fv * (A * B) = 3 * (Fv * (A * B)) := by ring
    _ ≤ 3 * ((1.7811 * lh + 2.50637 / lh) *
      ((tb - 9.39816 + (tb - 0.6931471803) * mh) * (0.60428 * (tb - 8.011775) + 2 * 0.1281))) :=
        mul_le_mul_of_nonneg_left this (by norm_num)
    _ = _ := by ring

lemma T2 (σa σb ml sl rl eb : ℝ) (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808)
    (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126)
    (htl : ta ≤ t) (hth : t ≤ tb) (hta : 19 ≤ ta)
    (hσa : 0 ≤ σa) (hσa2 : tb - 1.7917594688 + 4.0794415424 ≤ σa ^ 2)
    (hσb : 0 ≤ σb) (hσb2 : tb - 1.7917594688 ≤ σb ^ 2)
    (hsl : 0 < sl) (hsl2 : sl ^ 2 ≤ ta - 1.7917594696 + 4.0794415409)
    (hrl : 0 < rl) (hrl2 : rl ^ 2 ≤ ta - 1.7917594696)
    (hml : ml ≤ sl * rl / (sl + rl)) (hσml : 0 ≤ σa + σb - ml)
    (heb : 0 ≤ eb) (heb2 : tb + 11.25451 ≤ eb ^ 2) :
    2 * 1.93768 / 3 * (sqrt (3 / 8) * ((t + (2 * L2 - L3 + 2)) ^ ((3 : ℝ) / 2) - (t - (L2 + L3)) ^ ((3 : ℝ) / 2)) +
      0.000875 * (t + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2)) ^ ((3 : ℝ) / 2)) ≤
    2 * 1.93768 / 3 * (0.61238 * 4.0794415424 * (σa + σb - ml) + 0.000875 * ((tb + 11.25451) * eb)) := by
  obtain ⟨hL2l, hL2h⟩ := hL2; obtain ⟨hL3l, hL3h⟩ := hL3; obtain ⟨hL5l, hL5h⟩ := hL5
  have hx0 : 0 ≤ (t + (2 * L2 - L3 + 2)) ^ ((3 : ℝ) / 2) - (t - (L2 + L3)) ^ ((3 : ℝ) / 2) := by
    rw [sub_nonneg]
    apply Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  set p := t - (L2 + L3) with hpdef
  set d := 3 * L2 + 2 with hddef
  have hd : t + (2 * L2 - L3 + 2) = p + d := by rw [hpdef, hddef]; ring
  have hpp : 0 ≤ p := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hdh : d ≤ 4.0794415424 := by linarith
  have hpd : 0 ≤ p + d := by linarith
  have hpa : p + d ≤ tb - 1.7917594688 + 4.0794415424 := by linarith
  have hpb : p ≤ tb - 1.7917594688 := by linarith
  have hpc : ta - 1.7917594696 + 4.0794415409 ≤ p + d := by linarith
  have hpe : ta - 1.7917594696 ≤ p := by linarith
  have hT2b : (t + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2)) ^ ((3 : ℝ) / 2) ≤ (tb + 11.25451) * eb := by
    rw [rpow32 (by linarith)]
    apply mul_le_mul (by linarith) (sqrt_le_of heb (by linarith)) (Real.sqrt_nonneg _) (by linarith)
  rw [hd] at hx0 ⊢
  clear_value p d
  have hT2a : (p + d) ^ ((3 : ℝ) / 2) - p ^ ((3 : ℝ) / 2) ≤ 4.0794415424 * (σa + σb - ml) := by
    rw [rpow32 hpd, rpow32 hpp]
    have hs := Real.sq_sqrt hpd
    have hr := Real.sq_sqrt hpp
    have e1 : (p + d) * sqrt (p + d) = sqrt (p + d) * sqrt (p + d) ^ 2 := by rw [hs]; ring
    have e2 : p * sqrt p = sqrt p * sqrt p ^ 2 := by rw [hr]; ring
    rw [e1, e2]
    have hsa : sqrt (p + d) ≤ σa := sqrt_le_of hσa (le_trans hpa hσa2)
    have hrb : sqrt p ≤ σb := sqrt_le_of hσb (le_trans hpb hσb2)
    have hsl' : sl ≤ sqrt (p + d) := le_sqrt_of (le_trans hsl2 hpc)
    have hrl' : rl ≤ sqrt p := le_sqrt_of (le_trans hrl2 hpe)
    have hrs : sqrt p ≤ sqrt (p + d) := Real.sqrt_le_sqrt (by linarith)
    have := cube_diff (Real.sqrt_nonneg p) hrs hd0 (by rw [hs, hr])
      (by linarith : sqrt (p + d) + sqrt p ≤ σa + σb) hsl hrl hsl' hrl' hml
    calc _ ≤ d * (σa + σb - ml) := this
      _ ≤ 4.0794415424 * (σa + σb - ml) := mul_le_mul_of_nonneg_right hdh hσml
  have hs38 : sqrt (3 / 8) ≤ 0.61238 := sqrt_le_of (by norm_num) (by norm_num)
  have := mul_le_mul hs38 hT2a hx0 (by norm_num)
  have h3 : 0 ≤ (t + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg (by linarith) _
  nlinarith

lemma T3 (a3 b3 : ℝ) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888) (htl : ta ≤ t) (hth : t ≤ tb)
    (hta : 19 ≤ ta) (ha3 : 0 ≤ a3) (ha32 : tb - 1.0986122885 ≤ a3 ^ 2)
    (hb3 : 0 ≤ b3) (hb32 : 1 / (ta - 1.0986122888) ≤ b3 ^ 2) :
    (1.93768 * 0.70712 * (sqrt (t - L3) + sqrt (1 / (t - L3))) + 3.9086) * sqrt 3 ≤
      (1.93768 * 0.70712 * (a3 + b3) + 3.9086) * 1.7320509 := by
  obtain ⟨hL3l, hL3h⟩ := hL3
  have hs3 : sqrt 3 ≤ 1.7320509 := sqrt_le_of (by norm_num) (by norm_num)
  have ha3' : sqrt (t - L3) ≤ a3 := sqrt_le_of ha3 (by linarith)
  have hb3' : sqrt (1 / (t - L3)) ≤ b3 := by
    apply sqrt_le_of hb3
    refine le_trans ?_ hb32
    apply one_div_le_one_div_of_le (by linarith) (by linarith)
  apply mul_le_mul (by linarith) hs3 (Real.sqrt_nonneg _) (by positivity)

lemma T4 (k4n : ℝ) (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (hegl : 0 ≤ eg) (hegh : eg ≤ 1.7811)
    (ht : 19 ≤ t) (hth : t ≤ tb)
    (hl : ∀ p : ℝ, 0 < p → p ≤ tb - 1.7917594688 → log p ≤ lh)
    (hk4 : 0 ≤ k4n) (hk42 : 2 * (1.7811 * lh + 2.50637 / lh) * ((tb + 11.25451) / 2.980829252) ≤ k4n ^ 2) :
    1.93768 * sqrt (2 * F eg (log (t - (L2 + L3)))) *
      sqrt ((t + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2)) / (3 * L2 + 2 - L3)) / sqrt (500 * sqrt 6) ≤
    1.93768 * k4n / 34.99 := by
  obtain ⟨hF0, hFh, hlh2⟩ := Fbound t L2 L3 eg tb lh hL2.1 hL3.1 (by linarith [hL2.2]) (by linarith [hL3.2]) hegl hegh ht hth hl
  obtain ⟨hL2l, hL2h⟩ := hL2; obtain ⟨hL3l, hL3h⟩ := hL3; obtain ⟨hL5l, hL5h⟩ := hL5
  set Fv := F eg (log (t - (L2 + L3)))
  clear_value Fv
  set L83 := 3 * L2 + 2 - L3 with hL83
  have hL83p : 2.980829252 ≤ L83 := by linarith
  set w := t + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2) with hw
  have hw0 : 0 ≤ w := by linarith
  have hwh : w ≤ tb + 11.25451 := by linarith
  clear_value w L83
  have h6 : (2.4494 : ℝ) ≤ sqrt 6 := le_sqrt_of (by norm_num)
  have h500 : (34.99 : ℝ) ≤ sqrt (500 * sqrt 6) := le_sqrt_of (by nlinarith)
  have hQ : w / L83 ≤ (tb + 11.25451) / 2.980829252 := by
    calc _ ≤ (tb + 11.25451) / L83 := div_le_div_of_nonneg_right hwh (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by norm_num) hL83p
  have hQ0 : 0 ≤ w / L83 := div_nonneg hw0 (by linarith)
  have hFn : 0 ≤ 1.7811 * lh + 2.50637 / lh := by
    have : 0 ≤ 2.50637 / lh := div_nonneg (by norm_num) (by linarith)
    linarith
  rw [mul_assoc, ← Real.sqrt_mul (mul_nonneg (by norm_num) hF0)]
  have hk : sqrt (2 * Fv * (w / L83)) ≤ k4n := by
    apply sqrt_le_of hk4
    refine le_trans ?_ hk42
    have := mul_le_mul hFh hQ hQ0 hFn
    nlinarith
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  have := mul_le_mul hk h500 (by norm_num) hk4
  nlinarith [Real.sqrt_nonneg (2 * Fv * (w / L83))]

lemma Rbound (qa : ℝ) (htl : ta ≤ t) (hta : 19 ≤ ta) (hqa : 0 ≤ qa) (hqa2 : qa ^ 2 ≤ 3 * ta) :
    3 * ta * qa ≤ (3 * t) ^ ((3 : ℝ) / 2) := by
  rw [rpow32 (by linarith)]
  exact mul_le_mul (by linarith) (le_sqrt_of (by linarith)) hqa (by linarith)

end

lemma interval_ok (t L2 L3 L5 eg ta tb lh mh s1 σa σb ml sl rl eb a3 b3 k4n qa : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : ta ≤ t ∧ t ≤ tb) (hta : 19 ≤ ta)
    (hl : ∀ p : ℝ, 0 < p → p ≤ tb - 1.7917594688 → log p ≤ lh)
    (hm : ∀ z : ℝ, 0 < z → z ≤ (tb - 6.417108) / 2.980829252 → log z ≤ mh) (hmh : 0 ≤ mh)
    (hs1n : 0 ≤ s1)
    (hs1 : 3 * (1.7811 * lh + 2.50637 / lh) * (tb - 9.39816 + (tb - 0.6931471803) * mh) *
      (0.60428 * (tb - 8.011775) + 2 * 0.1281) ≤ s1 ^ 2)
    (hσa : 0 ≤ σa) (hσa2 : tb - 1.7917594688 + 4.0794415424 ≤ σa ^ 2)
    (hσb : 0 ≤ σb) (hσb2 : tb - 1.7917594688 ≤ σb ^ 2)
    (hsl : 0 < sl) (hsl2 : sl ^ 2 ≤ ta - 1.7917594696 + 4.0794415409)
    (hrl : 0 < rl) (hrl2 : rl ^ 2 ≤ ta - 1.7917594696)
    (hml : ml ≤ sl * rl / (sl + rl)) (hσml : 0 ≤ σa + σb - ml)
    (heb : 0 ≤ eb) (heb2 : tb + 11.25451 ≤ eb ^ 2)
    (ha3 : 0 ≤ a3) (ha32 : tb - 1.0986122885 ≤ a3 ^ 2)
    (hb3 : 0 ≤ b3) (hb32 : 1 / (ta - 1.0986122888) ≤ b3 ^ 2)
    (hk4 : 0 ≤ k4n) (hk42 : 2 * (1.7811 * lh + 2.50637 / lh) * ((tb + 11.25451) / 2.980829252) ≤ k4n ^ 2)
    (hqa : 0 ≤ qa) (hqa2 : qa ^ 2 ≤ 3 * ta)
    (hfin : s1 + 2 * 1.93768 / 3 * (0.61238 * 4.0794415424 * (σa + σb - ml) +
        0.000875 * ((tb + 11.25451) * eb)) +
      (1.93768 * 0.70712 * (a3 + b3) + 3.9086) * 1.7320509 + 1.93768 * k4n / 34.99 ≤
        0.24956 * (3 * ta * qa)) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) := by
  have h19 : 19 ≤ t := le_trans hta ht.1
  have h1 := T1 t L2 L3 L5 eg tb lh mh s1 hL2 hL3 hL5 heg.1 heg.2 h19 ht.2 hl hm hmh hs1n hs1
  have h2 := T2 t L2 L3 L5 ta tb σa σb ml sl rl eb hL2 hL3 hL5 ht.1 ht.2 hta hσa hσa2 hσb hσb2 hsl hsl2
    hrl hrl2 hml hσml heb heb2
  have h3 := T3 t L3 ta tb a3 b3 hL3 ht.1 ht.2 hta ha3 ha32 hb3 hb32
  have h4 := T4 t L2 L3 L5 eg tb lh k4n hL2 hL3 hL5 heg.1 heg.2 h19 ht.2 hl hk4 hk42
  have h5 := Rbound t ta qa ht.1 hta hqa hqa2
  unfold Ktot
  linarith


lemma int_0 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 19.1882 ≤ t ∧ t ≤ 19.377) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 19.1882 19.377 2.86733 1.473232 69.239608 4.6545335 4.193476
    2.1951834 4.6342078 4.170904 5.5345741 4.2753232 0.2351179 11.0871955 7.5871338
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 1 2 0 18 (by norm_num) (by norm_num))
    (log_upper_num 2 0 0 4 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_1 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 19.377 ≤ t ∧ t ≤ 19.579) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 19.377 19.579 2.878552 1.490173 70.6868783 4.6761825 4.2174923
    2.205996 4.6545334 4.1934759 5.552793 4.2988822 0.2339005 11.1390996 7.6243688
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 1 2 0 18 (by norm_num) (by norm_num))
    (log_upper_num 2 0 0 4 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_2 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 19.579 ≤ t ∧ t ≤ 19.797) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 19.579 19.797 2.890663 1.507168 72.2369988 4.6994343 4.2432583
    2.2175044 4.6761824 4.2174922 5.5723882 4.3241633 0.2326187 11.195098 7.6640067
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 1 2 0 18 (by norm_num) (by norm_num))
    (log_upper_num 0 0 1 5 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_3 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 19.797 ≤ t ∧ t ≤ 20.038) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 19.797 20.038 2.904052 1.523338 73.9166088 4.7250061 4.2715619
    2.2298555 4.6994342 4.2432582 5.5939709 4.3519407 0.2312587 11.2569847 7.7065556
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 1 2 0 18 (by norm_num) (by norm_num))
    (log_upper_num 0 0 1 5 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_4 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 20.038 ≤ t ∧ t ≤ 20.304) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 20.038 20.304 2.91883 1.541185 75.7845115 4.7530709 4.3025854
    2.2434283 4.725006 4.2715618 5.6176962 4.3823953 0.2297826 11.3252675 7.7533218
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 1 2 0 18 (by norm_num) (by norm_num))
    (log_upper_num 0 0 1 5 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_5 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 20.304 ≤ t ∧ t ≤ 20.598) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 20.304 20.598 2.935163 1.560911 77.8662215 4.7838983 4.3366163
    2.2583115 4.7530708 4.3025853 5.6438028 4.4158112 0.2281858 11.4007092 7.804614
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 1 2 0 18 (by norm_num) (by norm_num))
    (log_upper_num 0 0 1 5 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_6 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 20.598 ≤ t ∧ t ≤ 20.924) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 20.598 20.924 2.952345 1.582784 80.18652 4.8178504 4.3740417
    2.2746447 4.7838982 4.3366162 5.6726106 4.452571 0.226459 11.483025 7.8609159
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 2 0 1 20 (by norm_num) (by norm_num))
    (log_upper_num 0 0 1 5 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_7 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 20.924 ≤ t ∧ t ≤ 21.286) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 20.924 21.286 2.970445 1.607073 82.7786279 4.8552737 4.4152283
    2.2926159 4.8178503 4.3740416 5.704429 4.4930377 0.2245894 11.572993 7.9228782
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 2 0 1 20 (by norm_num) (by norm_num))
    (log_upper_num 0 0 1 5 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_8 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 21.286 ≤ t ∧ t ≤ 21.688) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 21.286 21.688 2.990545 1.634045 85.6878824 4.896497 4.4605203
    2.3124035 4.8552736 4.4152282 5.7395567 4.5375531 0.2225666 11.6728191 7.99112
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 2 0 1 20 (by norm_num) (by norm_num))
    (log_upper_num 0 0 1 5 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_9 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 21.688 ≤ t ∧ t ≤ 22.134) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 21.688 22.134 3.012845 1.66397 88.9534631 4.9418299 4.5102374
    2.3341758 4.8964969 4.4605202 5.7782792 4.5864352 0.2203831 11.783473 8.0662258
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 2 0 1 20 (by norm_num) (by norm_num))
    (log_upper_num 0 0 1 5 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_10 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 22.134 ≤ t ∧ t ≤ 22.628) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 22.134 22.628 3.037545 1.697115 92.6170333 4.9915611 4.5646732
    2.35809 4.9418298 4.5102373 5.8208685 4.6399772 0.2180343 11.9059202 8.1487422
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 2 0 1 20 (by norm_num) (by norm_num))
    (log_upper_num 0 0 1 5 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_11 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 22.628 ≤ t ∧ t ≤ 23.188) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 22.628 23.188 3.065545 1.729468 96.7215707 5.0473441 4.6256071
    2.3842911 4.991561 4.5646731 5.8687742 4.6999349 0.2155184 12.0445868 8.2391747
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 2 0 1 20 (by norm_num) (by norm_num))
    (log_upper_num 1 1 0 6 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_12 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 23.188 ≤ t ∧ t ≤ 23.828) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 23.188 23.828 3.096231 1.765253 101.4419211 5.1103505 4.6942775
    2.4136408 5.047344 4.625607 5.9230491 4.7675348 0.212769 12.2009642 8.3405035
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 3 1 0 24 (by norm_num) (by norm_num))
    (log_upper_num 1 1 0 6 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_13 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 23.828 ≤ t ∧ t ≤ 24.565) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 23.828 24.565 3.126939 1.80646 106.9086234 5.1819574 4.7721317
    2.4467427 5.1103504 4.6942774 5.9849403 4.8442118 0.2097521 12.373933 8.4548211
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 3 1 0 24 (by norm_num) (by norm_num))
    (log_upper_num 1 1 0 6 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_14 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 24.565 ≤ t ∧ t ≤ 25.414) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 24.565 25.414 3.162314 1.85393 113.3189572 5.2632388 4.8602717
    2.4843039 5.1819573 4.7721316 6.055453 4.9310636 0.206432 12.5727044 8.5845791
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 3 1 0 24 (by norm_num) (by norm_num))
    (log_upper_num 1 1 0 6 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_15 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 25.414 ≤ t ∧ t ≤ 26.391) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 25.414 26.391 3.202846 1.908557 120.8429078 5.3552481 4.9597622
    2.5268675 5.2632387 4.8602716 6.1355937 5.0291538 0.2027961 12.8005746 8.7316665
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 0 0 2 25 (by norm_num) (by norm_num))
    (log_upper_num 1 1 0 6 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_16 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 26.391 ≤ t ∧ t ≤ 27.539) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 26.391 27.539 3.248766 1.965181 129.6766351 5.461381 5.0741739
    2.5749617 5.355248 4.9597621 6.2284437 5.1420218 0.1988407 13.0649299 8.8979211
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 0 0 2 25 (by norm_num) (by norm_num))
    (log_upper_num 3 0 0 8 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_17 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 27.539 ≤ t ∧ t ≤ 28.923) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 27.539 28.923 3.300698 2.023219 140.2754497 5.5866522 5.2087658
    2.6303309 5.4613809 5.0741738 6.3385732 5.2748828 0.1944761 13.3771543 9.0893894
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 0 3 0 27 (by norm_num) (by norm_num))
    (log_upper_num 3 0 0 8 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_18 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 28.923 ≤ t ∧ t ≤ 30.596) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 28.923 30.596 3.361339 2.093375 153.3984792 5.7344296 5.3669583
    2.6955475 5.5866521 5.2087657 6.4691971 5.4311498 0.1895777 13.7494677 9.3149879
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 1 1 1 30 (by norm_num) (by norm_num))
    (log_upper_num 3 0 0 8 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_19 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 30.596 ≤ t ∧ t ≤ 32.646) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 30.596 32.646 3.429673 2.174913 169.7471503 5.9104723 5.5546594
    2.7723059 5.7344295 5.3669582 6.625746 5.6167062 0.1841231 14.1935036 9.5806054
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 1 1 1 30 (by norm_num) (by norm_num))
    (log_upper_num 0 2 0 9 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_20 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 32.646 ≤ t ∧ t ≤ 35.199) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 32.646 35.199 3.509713 2.268152 190.4778901 6.1226369 5.7798997
    2.8635222 5.9104722 5.5546593 6.8156812 5.8395538 0.1780403 14.7341407 9.8963629
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 5 0 0 32 (by norm_num) (by norm_num))
    (log_upper_num 1 0 1 10 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_21 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 35.199 ≤ t ∧ t ≤ 38.441) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 35.199 38.441 3.601554 2.376914 217.3355341 6.3819028 6.0538617
    2.9731667 6.1226368 5.7798996 7.0495043 6.1108419 0.171246 15.3978261 10.27604
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 2 2 0 36 (by norm_num) (by norm_num))
    (log_upper_num 1 0 1 10 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_22 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 38.441 ≤ t ∧ t ≤ 42.672) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 38.441 42.672 3.710886 2.498464 253.0067215 6.7051982 6.3937658
    3.1067777 6.3819026 6.0538616 7.3434672 6.4477429 0.1636436 16.2352315 10.7388546
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 3 0 1 40 (by norm_num) (by norm_num))
    (log_upper_num 2 1 0 12 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_23 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 42.672 ≤ t ∧ t ≤ 48.328) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 42.672 48.328 3.840707 2.645394 302.1297548 7.11447 6.8217477
    3.2728898 6.7051981 6.3937657 7.7189708 6.8723641 0.1550931 17.3077794 11.3144155
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 4 1 0 48 (by norm_num) (by norm_num))
    (log_upper_num 0 1 1 15 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_24 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 48.328 ≤ t ∧ t ≤ 56.165) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 48.328 56.165 3.995896 2.815669 372.0403577 7.6454354 7.3738213
    3.4825172 7.1144699 6.8217476 8.2109385 7.420673 0.1455104 18.7167772 12.0409301
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 1 3 0 54 (by norm_num) (by norm_num))
    (log_upper_num 4 0 0 16 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_25 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 56.165 ≤ t ∧ t ≤ 67.467) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 56.165 67.467 4.185059 3.019775 476.473519 8.3519269 8.1040262
    3.7535861 7.6454353 7.3738212 8.8725143 8.1466796 0.1347587 20.6238216 12.9805623
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 6 0 0 64 (by norm_num) (by norm_num))
    (log_upper_num 2 0 1 20 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_26 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 67.467 ≤ t ∧ t ≤ 84.596) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 67.467 84.596 4.416724 3.267216 641.3327384 9.3211417 9.0996836
    4.1130545 8.3519268 8.1040261 9.7903274 9.1376906 0.1227494 23.2896536 14.2267705
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 0 4 0 81 (by norm_num) (by norm_num))
    (log_upper_num 0 3 0 27 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_27 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 84.596 ≤ t ∧ t ≤ 112.227) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 84.596 112.227 4.70468 3.569542 920.2784788 10.7011534 10.5088173
    4.6045406 9.3211416 9.0996835 11.1122235 10.5417451 0.1094369 27.1732122 15.930725
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 2 3 0 108 (by norm_num) (by norm_num))
    (log_upper_num 2 2 0 36 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_28 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 112.227 ≤ t ∧ t ≤ 160.449) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 112.227 160.449 5.066782 3.945507 1435.6699088 12.7568289 12.5959216
    5.3020565 10.7011533 10.5088172 13.1035686 12.6234064 0.094861 33.1157247 18.3488691
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 5 0 1 160 (by norm_num) (by norm_num))
    (log_upper_num 1 0 2 50 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_29 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 160.449 ≤ t ∧ t ≤ 253.618) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 160.449 253.618 5.528766 4.41828 2501.199429 15.9970523 15.8690341
    6.3379322 12.7568288 12.5959215 16.2749044 15.8908587 0.079218 42.7854917 21.9396216
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 1 0 3 250 (by norm_num) (by norm_num))
    (log_upper_num 0 4 0 81 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_30 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 253.618 ≤ t ∧ t ≤ 459.296) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 253.618 459.296 6.125924 5.023506 5052.311245 21.4844987 21.3893488
    7.9663929 15.9970522 15.869034 21.6921763 21.4055458 0.0629293 59.7823884 27.583582
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 1 2 2 450 (by norm_num) (by norm_num))
    (log_upper_num 1 1 2 150 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_31 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 459.296 ≤ t ∧ t ≤ 1001.953) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 459.296 1001.953 6.907917 5.811545 12470.9682924 31.6897568 31.625326
    10.718409 21.4844986 21.3893487 31.8309207 31.6362828 0.0467169 92.79493 37.1199137
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 3 0 3 1000 (by norm_num) (by norm_num))
    (log_upper_num 2 4 0 324 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_32 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 1001.953 ≤ t ∧ t ≤ 2828.035) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 1001.953 2828.035 7.946881 6.852963 40521.682911 53.2007771 53.1624233
    15.8287542 31.6897567 31.6253259 53.284984 53.168942 0.0316093 166.0272032 54.8257147
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 6 2 1 2880 (by norm_num) (by norm_num))
    (log_upper_num 6 1 1 960 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_33 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 2828.035 ≤ t ∧ t ≤ 11312.14) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 2828.035 11312.14 9.333488 8.240928 190217.7425345 106.3692986 106.3501211
    26.5907965 53.200777 53.1624232 106.4114398 106.3533798 0.018808 358.2453672 92.1092014
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 1 2 4 11250 (by norm_num) (by norm_num))
    (log_upper_num 1 1 4 3750 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_34 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 11312.14 ≤ t ∧ t ≤ 45248.56) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 11312.14 45248.56 10.719902 9.627653 873055.7725958 212.7224664 212.7128775
    53.1798544 106.3692985 106.350121 212.7435417 212.7145068 0.0094027 766.0997349 184.2184029
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 3 2 4 45000 (by norm_num) (by norm_num))
    (log_upper_num 3 1 4 15000 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_35 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 45248.56 ≤ t ∧ t ≤ 180994.24) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 45248.56 180994.24 12.106226 11.013984 3940948.3839873 425.4368669 425.4320725
    106.3588358 212.7224663 212.7128774 425.4474052 425.4328871 0.0047012 1625.9824822 368.4368059
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 5 2 4 180000 (by norm_num) (by norm_num))
    (log_upper_num 1 5 3 60750 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_36 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 180994.24 ≤ t ∧ t ≤ 723976.96) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 180994.24 723976.96 13.492528 12.400305 17559899.2615973 850.8697008 850.8673036
    212.7172347 425.4368668 425.4320724 850.87497 850.8677109 0.0023506 3429.8495524 736.8736119
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 7 2 4 720000 (by norm_num) (by norm_num))
    (log_upper_num 3 5 3 243000 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_37 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 723976.96 ≤ t ∧ t ≤ 2895907.84) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 723976.96 2895907.84 14.878824 13.786606 77428785.6172915 1701.7373851 1701.7361865
    425.434251 850.8697007 850.8673035 1701.7400197 1701.7363901 0.0011753 7198.5338064 1473.7472239
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 9 2 4 2880000 (by norm_num) (by norm_num))
    (log_upper_num 5 5 3 972000 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_38 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 2895907.84 ≤ t ∧ t ≤ 11583631.36) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 2895907.84 11583631.36 16.265119 15.172902 338487807.811314 3403.4737619 3403.4731626
    850.8683928 1701.737385 1701.7361864 3403.4750792 3403.4732644 0.0005877 15045.0548539 2947.4944478
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 11 2 4 11520000 (by norm_num) (by norm_num))
    (log_upper_num 7 5 3 3888000 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_39 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 11583631.36 ≤ t ∧ t ≤ 46334525.44) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 11583631.36 46334525.44 17.651414 16.559197 1469092602.6343095 6806.9470197 6806.94672
    1701.736731 3403.4737618 3403.4731625 6806.9476783 6806.9467709 0.0002939 31333.6718583 5894.9888956
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 13 2 4 46080000 (by norm_num) (by norm_num))
    (log_upper_num 9 5 3 15552000 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_40 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 46334525.44 ≤ t ∧ t ≤ 185338101.76) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 46334525.44 185338101.76 19.037702 17.945491 6337095588.7483169 13613.8937872 13613.8936374
    3403.4734348 6806.9470196 6806.9467199 13613.8941165 13613.8936628 0.000147 65061.1452984 11789.9777913
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 0 10 5 184528125 (by norm_num) (by norm_num))
    (log_upper_num 11 5 3 62208000 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_41 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 185338101.76 ≤ t ∧ t ≤ 741352407.04) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 185338101.76 741352407.04 20.423997 19.331786 27191804382.9933828 27227.7874483 27227.7873734
    6806.946856 13613.8937871 13613.8936373 27227.787613 27227.7873861 0.0000735 134742.5082823 23579.9555826
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 2 10 5 738112500 (by norm_num) (by norm_num))
    (log_upper_num 13 5 3 248832000 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_42 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 741352407.04 ≤ t ∧ t ≤ 2965409628.16) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 741352407.04 2965409628.16 21.810291 20.71808 116142575557.9113399 54455.5748336 54455.5747961
    13613.8937053 27227.7874482 27227.7873733 54455.5749159 54455.5748025 0.0000368 278422.9967804 47159.9111653
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 4 10 5 2952450000 (by norm_num) (by norm_num))
    (log_upper_num 15 5 3 995328000 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_43 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 2965409628.16 ≤ t ∧ t ≤ 11861638512.64) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 2965409628.16 11861638512.64 23.196576 22.104374 494077147262.0675034 108911.1496356 108911.1496168
    27227.7874073 54455.5748335 54455.574796 108911.1496767 108911.14962 0.0000184 574172.0295263 94319.8223306
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 0 5 11 11865234375 (by norm_num) (by norm_num))
    (log_upper_num 17 5 3 3981312000 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_44 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 11861638512.64 ≤ t ∧ t ≤ 47446554050.56) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 11861638512.64 47446554050.56 24.58287 23.490669 2094354718451.8487336 217822.2992553 217822.2992459
    54455.574813 108911.1496355 108911.1496167 217822.2992759 217822.2992475 0.0000092 1181991.3212538 188639.6446612
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 2 5 11 47460937500 (by norm_num) (by norm_num))
    (log_upper_num 19 5 3 15925248000 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_45 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 47446554050.56 ≤ t ∧ t ≤ 189786216202.24) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 47446554050.56 189786216202.24 25.969165 24.876963 8849665003843.0320897 435644.5985027 435644.598498
    108911.1496252 217822.2992552 217822.2992458 435644.598513 435644.5984988 0.0000046 2429430.9257981 377279.2893224
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 4 5 11 189843750000 (by norm_num) (by norm_num))
    (log_upper_num 21 5 3 63700992000 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_46 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 189786216202.24 ≤ t ∧ t ≤ 759144864808.96) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 189786216202.24 759144864808.96 27.355459 26.263258 37287853671704.7924806 871289.1970014 871289.1969991
    217822.2992501 435644.5985026 435644.5984979 871289.1970065 871289.1969995 0.0000023 4986351.5041564 754558.5786449
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 6 5 11 759375000000 (by norm_num) (by norm_num))
    (log_upper_num 23 5 3 254803968000 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma int_47 (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 759144864808.96 ≤ t ∧ t ≤ 1000000000000) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_ok t L2 L3 L5 eg 759144864808.96 1000000000000 27.631022 26.53882 49612932299867.0281274 1000000.0000012 999999.9999992
    435644.5985 871289.1970013 871289.196999 1000000.0000057 999999.9999995 0.0000012 5751603.5474961 1509117.1572899
    hL2 hL3 hL5 heg ht (by norm_num)
    (log_upper_num 12 0 12 1000000000000 (by norm_num) (by norm_num))
    (log_upper_num 29 0 4 335544320000 (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

lemma tail_T1 (F A B v W : ℝ) (hF0 : 0 ≤ F) (hFh : F ≤ 7.2 * v) (hA0 : 0 ≤ A) (hAh : A ≤ W ^ 2 * (4.004 * v))
    (hB0 : 0 ≤ B) (hBh : B ≤ 0.61 * W ^ 2) (hv : v ^ 2 = W) (hW : 1000000 ≤ W) (hv0 : 0 ≤ v) :
    sqrt 3 * sqrt F * sqrt (A * B) ≤ 0.01 * W ^ 3 := by
  rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (mul_nonneg (by norm_num) hF0)]
  apply sqrt_le_of (by positivity)
  have hAB := mul_le_mul hAh hBh hB0 (by positivity)
  have h3 := mul_le_mul hFh hAB (mul_nonneg hA0 hB0) (by positivity)
  have e : 3 * (7.2 * v * (W ^ 2 * (4.004 * v) * (0.61 * W ^ 2))) = 52.756704 * W ^ 5 := by
    rw [← hv]; ring
  have h4 : 3 * F * (A * B) ≤ 52.756704 * W ^ 5 := by
    rw [← e, mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (by norm_num)
  have h5 : 52.756704 * W ^ 5 ≤ (0.01 * W ^ 3) ^ 2 := by
    have hW5 : 0 ≤ W ^ 5 := by positivity
    have : (0.01 * W ^ 3) ^ 2 = 0.0001 * W * W ^ 5 := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right (show 52.756704 ≤ 0.0001 * W by linarith) hW5
    linarith
  linarith

lemma tail_T2 (P D E s W : ℝ) (hD : 0 ≤ D) (hDh : D ≤ 5) (hP : 1 ≤ P) (hE : 0 ≤ E) (hEh : E ≤ 2 * W ^ 2)
    (hsP : P + D ≤ 4 * W ^ 2) (hW : 1000000 ≤ W) :
    2 * 1.93768 / 3 * (sqrt (3 / 8) * ((P + D) ^ ((3 : ℝ) / 2) - P ^ ((3 : ℝ) / 2)) +
      0.000875 * E ^ ((3 : ℝ) / 2)) ≤ 0.01 * W ^ 3 := by
  have hpd : 0 ≤ P + D := by linarith
  rw [rpow32 hpd, rpow32 (by linarith), rpow32 hE]
  have hs := Real.sq_sqrt hpd
  have hr := Real.sq_sqrt (show 0 ≤ P by linarith)
  have e1 : (P + D) * sqrt (P + D) = sqrt (P + D) * sqrt (P + D) ^ 2 := by rw [hs]; ring
  have e2 : P * sqrt P = sqrt P * sqrt P ^ 2 := by rw [hr]; ring
  rw [e1, e2]
  have hrs : sqrt P ≤ sqrt (P + D) := Real.sqrt_le_sqrt (by linarith)
  have hrl : (1 : ℝ) ≤ sqrt P := le_sqrt_of (by linarith)
  have hsl : (1 : ℝ) ≤ sqrt (P + D) := le_sqrt_of (by linarith)
  have hbig : sqrt (P + D) ≤ 2 * W := sqrt_le_of (by linarith) (by nlinarith)
  have hcd := cube_diff (Real.sqrt_nonneg P) hrs hD (by rw [hs, hr])
    (le_refl _) one_pos one_pos hsl hrl (le_refl _)
  have hcd2 : sqrt (P + D) * sqrt (P + D) ^ 2 - sqrt P * sqrt P ^ 2 ≤ 20 * W := by
    have : D * (sqrt (P + D) + sqrt P - 1 * 1 / (1 + 1)) ≤ 5 * (4 * W) :=
      mul_le_mul hDh (by linarith) (by linarith) (by norm_num)
    linarith
  have hcd0 : 0 ≤ sqrt (P + D) * sqrt (P + D) ^ 2 - sqrt P * sqrt P ^ 2 := by
    rw [hs, hr]; nlinarith [Real.sqrt_nonneg P]
  have hs38 : sqrt (3 / 8) ≤ 1 := sqrt_le_of (by norm_num) (by norm_num)
  have h1 : sqrt (3 / 8) * (sqrt (P + D) * sqrt (P + D) ^ 2 - sqrt P * sqrt P ^ 2) ≤ 20 * W := by
    have := mul_le_mul hs38 hcd2 hcd0 (by norm_num); linarith
  have hEs : sqrt E ≤ 2 * W := sqrt_le_of (by linarith) (by nlinarith)
  have h2 : E * sqrt E ≤ 2 * W ^ 2 * (2 * W) := mul_le_mul hEh hEs (Real.sqrt_nonneg _) (by positivity)
  have hW3 : 20 * W ≤ 0.001 * W ^ 3 := by nlinarith
  nlinarith

lemma tail_T3 (X s W : ℝ) (hX : 1 ≤ X) (hXs : X ≤ W ^ 2) (hW : 1000000 ≤ W) :
    (1.93768 * 0.70712 * (sqrt X + sqrt (1 / X)) + 3.9086) * sqrt 3 ≤ 0.01 * W ^ 3 := by
  have h1 : sqrt X ≤ W := sqrt_le_of (by linarith) hXs
  have h2 : sqrt (1 / X) ≤ 1 := sqrt_le_of (by norm_num) (by rw [div_le_iff₀ (by linarith)]; linarith)
  have h3 : sqrt 3 ≤ 2 := sqrt_le_of (by norm_num) (by norm_num)
  have := mul_le_mul (by linarith : 1.93768 * 0.70712 * (sqrt X + sqrt (1 / X)) + 3.9086 ≤
    1.93768 * 0.70712 * (W + 1) + 3.9086) h3 (Real.sqrt_nonneg _) (by positivity)
  nlinarith

lemma tail_T4 (F Q v W : ℝ) (hF0 : 0 ≤ F) (hFh : F ≤ 7.2 * v) (hQ0 : 0 ≤ Q) (hQ : Q ≤ W ^ 2)
    (hv : v ^ 2 = W) (hv0 : 0 ≤ v) (hW : 1000000 ≤ W) :
    1.93768 * sqrt (2 * F) * sqrt Q / sqrt (500 * sqrt 6) ≤ 0.01 * W ^ 3 := by
  have hvW : v ≤ W := by nlinarith
  have h1 : sqrt (2 * F) ≤ 4 * W := by
    apply sqrt_le_of (by linarith)
    have : 14.4 * W ≤ (4 * W) ^ 2 := by nlinarith
    linarith
  have h2 : sqrt Q ≤ W := sqrt_le_of (by linarith) hQ
  have h500 : (1 : ℝ) ≤ sqrt (500 * sqrt 6) := le_sqrt_of (by
    have : (1:ℝ) ≤ sqrt 6 := le_sqrt_of (by norm_num)
    nlinarith)
  rw [div_le_iff₀ (by linarith)]
  have hA := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by linarith)
  have hB : 0.01 * W ^ 3 * 1 ≤ 0.01 * W ^ 3 * sqrt (500 * sqrt 6) :=
    mul_le_mul_of_nonneg_left h500 (by positivity)
  have hW3 : 1.93768 * (4 * W * W) ≤ 0.01 * W ^ 3 := by nlinarith
  nlinarith [Real.sqrt_nonneg (2 * F), Real.sqrt_nonneg Q]

set_option maxHeartbeats 1000000 in
lemma tail_ok (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 1000000000000 ≤ t) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) := by
  obtain ⟨hL2l, hL2h⟩ := hL2; obtain ⟨hL3l, hL3h⟩ := hL3; obtain ⟨hL5l, hL5h⟩ := hL5
  obtain ⟨hegl, hegh⟩ := heg
  obtain ⟨W, hW0, rfl⟩ : ∃ W, 0 ≤ W ∧ t = W ^ 2 := ⟨sqrt t, Real.sqrt_nonneg _, (Real.sq_sqrt (by linarith)).symm⟩
  have hW : 1000000 ≤ W := le_of_pow_le_pow_left₀ two_ne_zero hW0 (by norm_num; linarith)
  obtain ⟨v, hv0, hv⟩ : ∃ v, 0 ≤ v ∧ v ^ 2 = W := ⟨sqrt W, Real.sqrt_nonneg _, Real.sq_sqrt hW0⟩
  have hv1 : 1000 ≤ v := le_of_pow_le_pow_left₀ two_ne_zero hv0 (by rw [hv]; norm_num; linarith)
  have hlogt : log (W ^ 2) ≤ 4 * v := by
    have h1 : log (W ^ 2) = 4 * log v := by
      rw [← hv, ← pow_mul, Real.log_pow]; push_cast; ring
    have h2 : log v ≤ v - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hlogmono : ∀ z, 0 < z → z ≤ W ^ 2 → log z ≤ 4 * v := fun z hz hzt =>
    (Real.log_le_log hz hzt).trans hlogt
  set p := W ^ 2 - (L2 + L3) with hpdef
  have hp1 : 7.39 ≤ p := by linarith
  have hpt : p ≤ W ^ 2 := by linarith
  have hℓ2 : 2 ≤ log p := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [exp_two_le]
  have hℓh : log p ≤ 4 * v := hlogmono p (by linarith) hpt
  have hFh : F eg (log p) ≤ 7.2 * v := by
    unfold F
    have h1 : eg * log p ≤ 1.7811 * (4 * v) := mul_le_mul hegh hℓh (by linarith) (by norm_num)
    have h2 : 2.50637 / log p ≤ 2.50637 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hℓ2
    linarith
  have hF0 : 0 ≤ F eg (log p) := by unfold F; positivity
  set q := W ^ 2 + ((L2 + L3) / 2 - (2 * L2 + L3 + 3 * L5)) with hqdef
  set L83 := 3 * L2 + 2 - L3 with hL83
  have hL83p : 2.98 ≤ L83 := by linarith
  have hr1 : 1 ≤ q / L83 := by rw [le_div_iff₀ (by linarith)]; linarith
  have hrt : q / L83 ≤ W ^ 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hm0 : 0 ≤ log (q / L83) := Real.log_nonneg hr1
  have hmh : log (q / L83) ≤ 4 * v := hlogmono _ (by linarith) hrt
  have hA0 : 0 ≤ W ^ 2 + ((L2 + L3) / 2 - (5 * L2 + 3 * L5) - 2) + (W ^ 2 - L2) * log (q / L83) := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ W ^ 2 - L2) hm0; linarith
  have hAh : W ^ 2 + ((L2 + L3) / 2 - (5 * L2 + 3 * L5) - 2) + (W ^ 2 - L2) * log (q / L83) ≤
      W ^ 2 * (4.004 * v) := by
    have := mul_le_mul (by linarith : W ^ 2 - L2 ≤ W ^ 2) hmh hm0 (by positivity)
    have : W ^ 2 ≤ W ^ 2 * (0.004 * v) := by
      have : (1:ℝ) ≤ 0.004 * v := by nlinarith
      nlinarith [sq_nonneg W]
    nlinarith
  have h1 := tail_T1 _ _ (0.60428 * (W ^ 2 + ((L2 + L3) / 2 - (3 * L2 + 3 * L5) - 2)) + 2 * 0.1281) v W
    hF0 hFh hA0 hAh (by nlinarith) (by nlinarith) hv hW hv0
  have h2 := tail_T2 p (3 * L2 + 2) (W ^ 2 + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2)) (sqrt W) W
    (by linarith) (by linarith) (by linarith) (by nlinarith) (by nlinarith) (by nlinarith) hW
  have h3 := tail_T3 (W ^ 2 - L3) (sqrt W) W (by nlinarith) (by linarith) hW
  have hQ : (W ^ 2 + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2)) / L83 ≤ W ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h4 := tail_T4 (F eg (log p)) ((W ^ 2 + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2)) / L83) v W hF0 hFh
    (div_nonneg (by nlinarith) (by linarith)) hQ hv hv0 hW
  have hR : W ^ 3 ≤ (3 * W ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [rpow32 (by positivity)]
    have h1 : W ≤ sqrt (3 * W ^ 2) := le_sqrt_of (by nlinarith)
    have := mul_le_mul (by nlinarith : W ^ 2 ≤ 3 * W ^ 2) h1 hW0 (by positivity)
    nlinarith
  have hd : W ^ 2 + (2 * L2 - L3 + 2) = p + (3 * L2 + 2) := by rw [hpdef]; ring
  unfold Ktot
  rw [hd, ← hqdef, ← hL83, ← hpdef]
  have hW3 : 0 ≤ W ^ 3 := by positivity
  linarith

lemma logK_aux (a K c : ℝ) (ha : 0 < a) (hK : 0 < K) (hc : log K = c) : log (a * K) = log a + c := by
  rw [Real.log_mul ha.ne' hK.ne', hc]

lemma log_sqrt6 : log (√6) = (log 2 + log 3) / 2 := by
  rw [Real.log_sqrt (by norm_num), show (6:ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

section red
variable (a : ℝ) (ha0 : 0 < a)
include ha0

lemma redE1 : log (a ^ 3 / (500 * √6 * a * rexp 2 * (8 * (a / 6)))) =
    log a + ((log 2 + log 3) / 2 - (5 * log 2 + 3 * log 5) - 2) := by
  have hs6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  rw [show a ^ 3 / (500 * √6 * a * rexp 2 * (8 * (a / 6))) = a * (√6 / (2 ^ 5 * 5 ^ 3 * rexp 2)) by
    field_simp; nlinarith [hs6]]
  apply logK_aux a _ _ ha0 (by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp, log_sqrt6]
  push_cast; ring

lemma redE2 : log (3 * (a / 6)) = log a - log 2 := by
  rw [show 3 * (a / 6) = a / 2 by ring, Real.log_div ha0.ne' (by norm_num)]

lemma redE3 : log (a ^ 3 / (3 * (500 * √6 * a) * (a / 6))) =
    log a + ((log 2 + log 3) / 2 - (2 * log 2 + log 3 + 3 * log 5)) := by
  have hs6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  rw [show a ^ 3 / (3 * (500 * √6 * a) * (a / 6)) = a * (√6 / (2 ^ 2 * 3 * 5 ^ 3)) by
    field_simp; nlinarith [hs6]]
  apply logK_aux a _ _ ha0 (by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, log_sqrt6]
  push_cast; ring

lemma redE4 : log (8 * rexp 2 / 3) = 3 * log 2 + 2 - log 3 := by
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
    show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
  push_cast; ring

lemma redE5 : log (a ^ 3 / (500 * √6 * a * rexp 2 * (2 * (a / 6)))) =
    log a + ((log 2 + log 3) / 2 - (3 * log 2 + 3 * log 5) - 2) := by
  have hs6 : √6 * √6 = 6 := Real.mul_self_sqrt (by norm_num)
  rw [show a ^ 3 / (500 * √6 * a * rexp 2 * (2 * (a / 6))) = a * (√6 / (2 ^ 3 * 5 ^ 3 * rexp 2)) by
    field_simp; nlinarith [hs6]]
  apply logK_aux a _ _ ha0 (by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp, log_sqrt6]
  push_cast; ring

lemma redE6 : log (a / 6) = log a - (log 2 + log 3) := by
  rw [Real.log_div ha0.ne' (by norm_num), show (6:ℝ) = 2 * 3 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]

lemma redE7 : log (8 * rexp 2 * (a / 6)) = log a + (2 * log 2 - log 3 + 2) := by
  rw [show 8 * rexp 2 * (a / 6) = a * (2 ^ 2 * rexp 2 / 3) by ring]
  apply logK_aux a _ _ ha0 (by positivity)
  rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp]
  push_cast; ring

lemma redE8 : log (rexp 2 * (500 * √6 * a)) = log a + (2 + (2 * log 2 + 3 * log 5) + (log 2 + log 3) / 2) := by
  rw [show rexp 2 * (500 * √6 * a) = a * (2 ^ 2 * 5 ^ 3 * √6 * rexp 2) by ring]
  apply logK_aux a _ _ ha0 (by positivity)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp, log_sqrt6]
  push_cast; ring

lemma redE9 : log (a / 3) = log a - log 3 := Real.log_div ha0.ne' (by norm_num)

lemma redA (c : ℝ) (hc : 0 < c) : a ^ 3 / √(c * a) = a ^ 2 * √a / √c := by
  have hr0 : 0 < √a := Real.sqrt_pos.2 ha0
  have hra : √a ^ 2 = a := Real.sq_sqrt ha0.le
  rw [Real.sqrt_mul hc.le, div_eq_div_iff (by positivity) (by positivity)]
  have : a ^ 3 = a ^ 2 * √a ^ 2 := by rw [hra]; ring
  rw [this]; ring

lemma redS1 : 2 * a ^ 3 / √(8 * (a / 6)) = a ^ 2 * √a * √3 := by
  rw [mul_div_assoc, show 8 * (a / 6) = 4 / 3 * a by ring, redA a ha0 (4 / 3) (by norm_num)]
  have h43 : (2 : ℝ) / √(4 / 3) = √3 := by
    rw [div_eq_iff (by positivity), ← Real.sqrt_mul (by norm_num),
      show (3 : ℝ) * (4 / 3) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h43]; ring

lemma redS2 : a ^ 3 / √(16 * (a / 6)) = a ^ 2 * √a * √(3 / 8) := by
  rw [show 16 * (a / 6) = 8 / 3 * a by ring, redA a ha0 (8 / 3) (by norm_num)]
  have : (1 : ℝ) / √(8 / 3) = √(3 / 8) := by
    rw [one_div, ← Real.sqrt_inv]; norm_num
  rw [← this]; ring

lemma redS3 : a ^ 3 / √(a / 3) = a ^ 2 * √a * √3 := by
  rw [show a / 3 = 1 / 3 * a by ring, redA a ha0 (1 / 3) (by norm_num)]
  have : (1 : ℝ) / √(1 / 3) = √3 := by
    rw [one_div, ← Real.sqrt_inv]; norm_num
  rw [← this]; ring

lemma redS4 : a ^ 3 / √(500 * √6 * a) = a ^ 2 * √a / √(500 * √6) := redA a ha0 _ (by positivity)

end red

lemma redSmall (a : ℝ) (ha : 2e8 ≤ a) :
    a ^ 3 / 4 / √(a ^ 3 / (500 * √6 * a) - a / 6) ≤ a ^ 2 * √a * 0.000875 := by
  have ha0 : 0 < a := by linarith
  have hr0 : 0 < √a := Real.sqrt_pos.2 ha0
  have hra : √a ^ 2 = a := Real.sq_sqrt ha0.le
  have h6u : √6 ≤ 2.4495 := sqrt_le_of (by norm_num) (by norm_num)
  have h6p : 0 < √6 := by positivity
  have hD : a ^ 3 / (500 * √6 * a) - a / 6 = a ^ 2 / (500 * √6) - a / 6 := by
    rw [show a ^ 3 = a ^ 2 * a by ring, mul_div_mul_right _ _ ha0.ne']
  have hDl : 81700 * a ≤ a ^ 2 / (500 * √6) - a / 6 := by
    have h1 : 163000 * a ≤ a ^ 2 / (500 * √6) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hDs : 285.8 * √a ≤ √(a ^ 3 / (500 * √6 * a) - a / 6) := by
    rw [hD]
    calc 285.8 * √a ≤ √81700 * √a := by
          apply mul_le_mul_of_nonneg_right (le_sqrt_of (by norm_num)) hr0.le
      _ = √(81700 * a) := (Real.sqrt_mul (by norm_num) a).symm
      _ ≤ _ := Real.sqrt_le_sqrt hDl
  have hpos : 0 < √(a ^ 3 / (500 * √6 * a) - a / 6) := by linarith [mul_pos (by norm_num : (0:ℝ) < 285.8) hr0]
  rw [div_le_iff₀ hpos]
  have e : a ^ 3 / 4 = a ^ 2 * √a * √a / 4 := by
    have : a ^ 3 = a ^ 2 * √a ^ 2 := by rw [hra]; ring
    rw [this]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hDs (show 0 ≤ a ^ 2 * √a * 0.000875 by positivity)
  nlinarith [mul_pos (pow_pos ha0 2) hr0]

lemma redyQ (a : ℝ) (ha : 2e8 ≤ a) :
    1 / √(2 * (1 - a / 6 / (a ^ 3 / (500 * √6 * a)))) ≤ 0.70712 := by
  have ha0 : 0 < a := by linarith
  have h6u : √6 ≤ 2.4495 := sqrt_le_of (by norm_num) (by norm_num)
  have h6p : 0 < √6 := by positivity
  have e : a / 6 / (a ^ 3 / (500 * √6 * a)) = 500 * √6 / (6 * a) := by
    field_simp
  rw [e]
  have h1 : 500 * √6 / (6 * a) ≤ 0.000005 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : (1.41421 : ℝ) ≤ √(2 * (1 - 500 * √6 / (6 * a))) := le_sqrt_of (by nlinarith)
  rw [div_le_iff₀ (by linarith)]
  nlinarith

set_option maxHeartbeats 1000000 in
lemma reduce (a : ℝ) (ha : 2e8 ≤ a) :
    2 * a ^ 3 * √(rexp eulerMascheroniConstant * log (log (a / 6)) + 2.50637 / log (log (a / 6))) / √(8 * (a / 6)) *
            √((log (a ^ 3 / (500 * √6 * a * rexp 2 * (8 * (a / 6)))) +
                  log (3 * (a / 6)) * log (log (a ^ 3 / (3 * (500 * √6 * a) * (a / 6))) / log (8 * rexp 2 / 3))) *
                (0.60428 * log (a ^ 3 / (500 * √6 * a * rexp 2 * (2 * (a / 6)))) + 2 * 0.1281)) +
          2 * 1.93768 / 3 *
            (a ^ 3 / √(16 * (a / 6)) * (log (8 * rexp 2 * (a / 6)) ^ ((3:ℝ) / 2) - log (a / 6) ^ ((3:ℝ) / 2)) +
              a ^ 3 / 4 / √(a ^ 3 / (500 * √6 * a) - a / 6) *
                (log (rexp 2 * (500 * √6 * a)) ^ ((3:ℝ) / 2) - log (a / 6) ^ ((3:ℝ) / 2))) +
        (1.93768 / √(2 * (1 - a / 6 / (a ^ 3 / (500 * √6 * a)))) * (√(log (a / 3)) + √(1 / log (a / 3))) + 3.9086) *
          (a ^ 3 / √(a / 3)) +
      1.93768 * √(2 * (rexp eulerMascheroniConstant * log (log (a / 6)) + 2.50637 / log (log (a / 6)))) *
          √(log (rexp 2 * (500 * √6 * a)) / log (8 * rexp 2 / 3)) *
        (a ^ 3 / √(500 * √6 * a)) ≤
    a ^ 2 * √a * Ktot (log a) (log 2) (log 3) (log 5) (rexp eulerMascheroniConstant) := by
  have ha0 : 0 < a := by linarith
  have hr0 : 0 < √a := Real.sqrt_pos.2 ha0
  have hpos6 : 0 < log (a / 6) := Real.log_pos (by linarith)
  have hposU : 0 < log (rexp 2 * (500 * √6 * a)) := by
    apply Real.log_pos
    have h1 : (1:ℝ) ≤ rexp 2 := Real.one_le_exp (by norm_num)
    have h2 : (1:ℝ) ≤ √6 := le_sqrt_of (by norm_num)
    have h3 : (1:ℝ) ≤ 500 * √6 * a := by nlinarith
    calc (1:ℝ) = 1 * 1 := by norm_num
      _ < rexp 2 * (500 * √6 * a) := by
        apply lt_of_lt_of_le (b := 1 * (500 * √6 * a)) (by nlinarith)
        exact mul_le_mul_of_nonneg_right h1 (by linarith)
  have hW2 : 0 ≤ log (a / 6) ^ ((3:ℝ) / 2) := Real.rpow_nonneg hpos6.le _
  have hW1 : 0 ≤ log (rexp 2 * (500 * √6 * a)) ^ ((3:ℝ) / 2) := Real.rpow_nonneg hposU.le _
  have hSm := redSmall a ha
  have hyQ := redyQ a ha
  have hSm0 : 0 ≤ a ^ 3 / 4 / √(a ^ 3 / (500 * √6 * a) - a / 6) := by positivity
  -- piece 2b
  have P2b : a ^ 3 / 4 / √(a ^ 3 / (500 * √6 * a) - a / 6) *
      (log (rexp 2 * (500 * √6 * a)) ^ ((3:ℝ) / 2) - log (a / 6) ^ ((3:ℝ) / 2)) ≤
      a ^ 2 * √a * 0.000875 * log (rexp 2 * (500 * √6 * a)) ^ ((3:ℝ) / 2) :=
    calc _ ≤ a ^ 3 / 4 / √(a ^ 3 / (500 * √6 * a) - a / 6) * log (rexp 2 * (500 * √6 * a)) ^ ((3:ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hSm0
      _ ≤ _ := mul_le_mul_of_nonneg_right hSm hW1
  have hS1 := redS1 a ha0
  have P1 : ∀ X Y : ℝ, 2 * a ^ 3 * X / √(8 * (a / 6)) * Y = a ^ 2 * √a * √3 * X * Y := by
    intro X Y; rw [mul_div_right_comm, hS1]
  have hlg3 : 0 < log (a / 3) := Real.log_pos (by linarith)
  have hSS : 0 ≤ √(log (a / 3)) + √(1 / log (a / 3)) := by positivity
  have P3 : (1.93768 / √(2 * (1 - a / 6 / (a ^ 3 / (500 * √6 * a)))) * (√(log (a / 3)) + √(1 / log (a / 3))) + 3.9086) *
          (a ^ 3 / √(a / 3)) ≤ a ^ 2 * √a * ((1.93768 * 0.70712 * (√(log (a / 3)) + √(1 / log (a / 3))) + 3.9086) * √3) := by
    rw [redS3 a ha0, div_eq_mul_one_div (1.93768 : ℝ)]
    have h3 : 0 ≤ a ^ 2 * √a * √3 := by positivity
    have := mul_le_mul_of_nonneg_left hyQ (show (0:ℝ) ≤ 1.93768 by norm_num)
    have := mul_le_mul_of_nonneg_right this hSS
    nlinarith
  rw [P1, redS2 a ha0, redS4 a ha0]
  simp only [redE1 a ha0, redE3 a ha0, redE5 a ha0, redE2 a ha0, redE7 a ha0, redE8 a ha0, redE4 a ha0, redE9 a ha0, redE6 a ha0] at P2b P3 ⊢
  unfold Ktot F
  linear_combination (2 * 1.93768 / 3) * P2b + P3
lemma all_t (t L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.7811)
    (ht : 19.1882 ≤ t) :
    Ktot t L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) := by
  rcases le_or_gt t 19.377 with h0 | h0
  · exact int_0 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨ht, h0⟩
  rcases le_or_gt t 19.579 with h1 | h1
  · exact int_1 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h0.le, h1⟩
  rcases le_or_gt t 19.797 with h2 | h2
  · exact int_2 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h1.le, h2⟩
  rcases le_or_gt t 20.038 with h3 | h3
  · exact int_3 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h2.le, h3⟩
  rcases le_or_gt t 20.304 with h4 | h4
  · exact int_4 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h3.le, h4⟩
  rcases le_or_gt t 20.598 with h5 | h5
  · exact int_5 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h4.le, h5⟩
  rcases le_or_gt t 20.924 with h6 | h6
  · exact int_6 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h5.le, h6⟩
  rcases le_or_gt t 21.286 with h7 | h7
  · exact int_7 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h6.le, h7⟩
  rcases le_or_gt t 21.688 with h8 | h8
  · exact int_8 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h7.le, h8⟩
  rcases le_or_gt t 22.134 with h9 | h9
  · exact int_9 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h8.le, h9⟩
  rcases le_or_gt t 22.628 with h10 | h10
  · exact int_10 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h9.le, h10⟩
  rcases le_or_gt t 23.188 with h11 | h11
  · exact int_11 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h10.le, h11⟩
  rcases le_or_gt t 23.828 with h12 | h12
  · exact int_12 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h11.le, h12⟩
  rcases le_or_gt t 24.565 with h13 | h13
  · exact int_13 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h12.le, h13⟩
  rcases le_or_gt t 25.414 with h14 | h14
  · exact int_14 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h13.le, h14⟩
  rcases le_or_gt t 26.391 with h15 | h15
  · exact int_15 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h14.le, h15⟩
  rcases le_or_gt t 27.539 with h16 | h16
  · exact int_16 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h15.le, h16⟩
  rcases le_or_gt t 28.923 with h17 | h17
  · exact int_17 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h16.le, h17⟩
  rcases le_or_gt t 30.596 with h18 | h18
  · exact int_18 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h17.le, h18⟩
  rcases le_or_gt t 32.646 with h19 | h19
  · exact int_19 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h18.le, h19⟩
  rcases le_or_gt t 35.199 with h20 | h20
  · exact int_20 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h19.le, h20⟩
  rcases le_or_gt t 38.441 with h21 | h21
  · exact int_21 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h20.le, h21⟩
  rcases le_or_gt t 42.672 with h22 | h22
  · exact int_22 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h21.le, h22⟩
  rcases le_or_gt t 48.328 with h23 | h23
  · exact int_23 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h22.le, h23⟩
  rcases le_or_gt t 56.165 with h24 | h24
  · exact int_24 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h23.le, h24⟩
  rcases le_or_gt t 67.467 with h25 | h25
  · exact int_25 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h24.le, h25⟩
  rcases le_or_gt t 84.596 with h26 | h26
  · exact int_26 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h25.le, h26⟩
  rcases le_or_gt t 112.227 with h27 | h27
  · exact int_27 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h26.le, h27⟩
  rcases le_or_gt t 160.449 with h28 | h28
  · exact int_28 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h27.le, h28⟩
  rcases le_or_gt t 253.618 with h29 | h29
  · exact int_29 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h28.le, h29⟩
  rcases le_or_gt t 459.296 with h30 | h30
  · exact int_30 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h29.le, h30⟩
  rcases le_or_gt t 1001.953 with h31 | h31
  · exact int_31 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h30.le, h31⟩
  rcases le_or_gt t 2828.035 with h32 | h32
  · exact int_32 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h31.le, h32⟩
  rcases le_or_gt t 11312.14 with h33 | h33
  · exact int_33 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h32.le, h33⟩
  rcases le_or_gt t 45248.56 with h34 | h34
  · exact int_34 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h33.le, h34⟩
  rcases le_or_gt t 180994.24 with h35 | h35
  · exact int_35 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h34.le, h35⟩
  rcases le_or_gt t 723976.96 with h36 | h36
  · exact int_36 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h35.le, h36⟩
  rcases le_or_gt t 2895907.84 with h37 | h37
  · exact int_37 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h36.le, h37⟩
  rcases le_or_gt t 11583631.36 with h38 | h38
  · exact int_38 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h37.le, h38⟩
  rcases le_or_gt t 46334525.44 with h39 | h39
  · exact int_39 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h38.le, h39⟩
  rcases le_or_gt t 185338101.76 with h40 | h40
  · exact int_40 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h39.le, h40⟩
  rcases le_or_gt t 741352407.04 with h41 | h41
  · exact int_41 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h40.le, h41⟩
  rcases le_or_gt t 2965409628.16 with h42 | h42
  · exact int_42 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h41.le, h42⟩
  rcases le_or_gt t 11861638512.64 with h43 | h43
  · exact int_43 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h42.le, h43⟩
  rcases le_or_gt t 47446554050.56 with h44 | h44
  · exact int_44 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h43.le, h44⟩
  rcases le_or_gt t 189786216202.24 with h45 | h45
  · exact int_45 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h44.le, h45⟩
  rcases le_or_gt t 759144864808.96 with h46 | h46
  · exact int_46 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h45.le, h46⟩
  rcases le_or_gt t 1000000000000 with h47 | h47
  · exact int_47 t L2 L3 L5 eg hL2 hL3 hL5 heg ⟨h46.le, h47⟩
  exact tail_ok t L2 L3 L5 eg hL2 hL3 hL5 heg h47.le

lemma exp_gamma_le : rexp eulerMascheroniConstant ≤ 1.7811 := by
  have h1 : rexp eulerMascheroniConstant ≤ rexp 0.57722 :=
    Real.exp_le_exp.2 LL_JSConstants.euler_lt_057722.le
  have h2 := Real.exp_bound' (x := 0.57722) (by norm_num) (by norm_num) (n := 10) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

lemma t_lower (a : ℝ) (ha : 1e25 ≤ a ^ 3) (ha0 : 0 < a) : 19.1882 ≤ log a := by
  have h10 : (57.5646 : ℝ) ≤ log (1e25) := by
    rw [show (1e25 : ℝ) = 2 ^ 25 * 5 ^ 25 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    have := Real.log_two_gt_d9; have := Real.log_five_gt_d9
    push_cast; linarith
  have : log (1e25) ≤ log (a ^ 3) := Real.log_le_log (by norm_num) ha
  rw [Real.log_pow] at this; push_cast at this; linarith

end CBT

open CBT in
theorem solution (x : ℝ) (hx1 : 1e25 ≤ x) :
    LL_Decomp119LeavesIIS124CaseBRatio.caseBDisplay x ≤
      0.24956 * x ^ ((5 : ℝ) / 6) * Real.log x ^ ((3 : ℝ) / 2) := by
  open LL_Decomp119LeavesIIS124CaseBRatio in
  have hx : 0 < x := by linarith
  unfold caseBDisplay U V frakF
  simp only []
  have ha : 0 < x ^ ((1:ℝ)/3) := Real.rpow_pos_of_pos hx _
  have ha3 : (x ^ ((1:ℝ)/3)) ^ 3 = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have h56 : x ^ ((5:ℝ)/6) = (x ^ ((1:ℝ)/3)) ^ 2 * √(x ^ ((1:ℝ)/3)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]; norm_num
  rw [h56]
  generalize x ^ ((1:ℝ)/3) = a at ha ha3 ⊢
  subst ha3
  have ha8 : (2e8 : ℝ) ≤ a := le_of_pow_le_pow_left₀ (n := 3) (by norm_num) ha.le (by norm_num; linarith)
  have ht := t_lower a hx1 ha
  have hK := all_t (log a) (log 2) (log 3) (log 5) (rexp eulerMascheroniConstant)
    ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩ ⟨Real.log_three_gt_d9, Real.log_three_lt_d9⟩
    ⟨Real.log_five_gt_d9, Real.log_five_lt_d9⟩ ⟨(Real.exp_pos _).le, exp_gamma_le⟩ ht
  have hR := reduce a ha8
  have hl3 : log (a ^ 3) = 3 * log a := by rw [Real.log_pow]; push_cast; ring
  rw [hl3]
  have hp : 0 ≤ a ^ 2 * √a := by positivity
  calc _ ≤ _ := hR
    _ ≤ a ^ 2 * √a * (0.24956 * (3 * log a) ^ ((3 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hK hp
    _ = _ := by ring
