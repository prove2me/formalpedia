-- Prove2me | solution 1 for LL_Decomp119LeavesIIS124CaseBRatio.caseB_ratio
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-11T23:58:58.535475+00:00
-- url     : https://prove2.me/submissions/d589cc5c-292e-4d77-996d-2ae6f833298b

import Mathlib
import Definitions.hex_9f.hex_f4.Def_LL_Decomp119LeavesIIS124CaseBRatio_U
import Definitions.hex_25.hex_38.Def_LL_Decomp119LeavesIIS124CaseBRatio_V
import Definitions.hex_76.hex_0e.Def_LL_Decomp119LeavesIIS124CaseBRatio_frakF
import Definitions.hex_6b.hex_a1.Def_LL_Decomp119LeavesIIS124CaseBRatio_caseBDisplay
import Theorems.hex_ad.hex_10.Thm_LL_JSConstants_euler_lt_057722
import Theorems.hex_84.hex_c8.Thm_LL_Decomp119LeavesIIS124CaseBRatio_caseB_ratio_high

open Real

namespace CBL

noncomputable def F (eg l : ℝ) : ℝ := eg * l + 2.50637 / l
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


noncomputable def Klow (t a L2 L3 L5 eg : ℝ) : ℝ :=
  sqrt 3 * sqrt (F eg (log (t - (L2 + L3)))) *
      sqrt ((t + ((L2 + L3) / 2 - (5 * L2 + 3 * L5) - 2) +
          (t - L2) * log ((t + ((L2 + L3) / 2 - (2 * L2 + L3 + 3 * L5))) / (3 * L2 + 2 - L3))) *
        (0.60428 * (t + ((L2 + L3) / 2 - (3 * L2 + 3 * L5) - 2)) + 2 * 0.1281)) +
    2 * 1.93768 / 3 * (sqrt (3 / 8) * ((t + (2 * L2 - L3 + 2)) ^ ((3 : ℝ) / 2) - (t - (L2 + L3)) ^ ((3 : ℝ) / 2)) +
      1 / (4 * sqrt (a / (500 * sqrt 6) - 1 / 6)) *
        ((t + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2)) ^ ((3 : ℝ) / 2) - (t - (L2 + L3)) ^ ((3 : ℝ) / 2))) +
    (1.93768 / sqrt (2 * (1 - 500 * sqrt 6 / (6 * a))) * (sqrt (t - L3) + sqrt (1 / (t - L3))) + 3.9086) * sqrt 3 +
    1.93768 * sqrt (2 * F eg (log (t - (L2 + L3)))) *
      sqrt ((t + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2)) / (3 * L2 + 2 - L3)) / sqrt (500 * sqrt 6)

lemma log_nd_le (i1 j1 k1 i2 j2 k2 : ℕ) :
    log ((2:ℝ) ^ i1 * 3 ^ j1 * 5 ^ k1 / (2 ^ i2 * 3 ^ j2 * 5 ^ k2)) ≤
      i1 * 0.6931471808 + j1 * 1.0986122888 + k1 * 1.6094379126 -
        (i2 * 0.6931471803 + j2 * 1.0986122885 + k2 * 1.6094379123) := by
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  have := Real.log_two_lt_d9; have := Real.log_three_lt_d9; have := Real.log_five_lt_d9
  have := Real.log_two_gt_d9; have := Real.log_three_gt_d9; have := Real.log_five_gt_d9
  have := (Nat.cast_nonneg i1 : (0:ℝ) ≤ i1); have := (Nat.cast_nonneg j1 : (0:ℝ) ≤ j1)
  have := (Nat.cast_nonneg k1 : (0:ℝ) ≤ k1); have := (Nat.cast_nonneg i2 : (0:ℝ) ≤ i2)
  have := (Nat.cast_nonneg j2 : (0:ℝ) ≤ j2); have := (Nat.cast_nonneg k2 : (0:ℝ) ≤ k2)
  nlinarith

lemma log_upper_q {ph lh : ℝ} (i1 j1 k1 i2 j2 k2 : ℕ) (c : ℝ)
    (hc : c = (2:ℝ) ^ i1 * 3 ^ j1 * 5 ^ k1 / (2 ^ i2 * 3 ^ j2 * 5 ^ k2))
    (hnum : i1 * 0.6931471808 + j1 * 1.0986122888 + k1 * 1.6094379126 -
        (i2 * 0.6931471803 + j2 * 1.0986122885 + k2 * 1.6094379123) + (ph - c) / c ≤ lh) :
    ∀ p : ℝ, 0 < p → p ≤ ph → log p ≤ lh := by
  intro p hp hph
  have hc0 : 0 < c := by rw [hc]; positivity
  have h1 := log_le_tangent hc0 hp
  have h2 := log_nd_le i1 j1 k1 i2 j2 k2
  rw [← hc] at h2
  have h3 : (p - c) / c ≤ (ph - c) / c := div_le_div_of_nonneg_right (by linarith) hc0.le
  linarith

lemma ca_le (i1 j1 k1 i2 j2 k2 : ℕ) (c a t ta : ℝ)
    (hc : c = (2:ℝ) ^ i1 * 3 ^ j1 * 5 ^ k1 / (2 ^ i2 * 3 ^ j2 * 5 ^ k2))
    (ha : 0 < a) (hat : t = log a) (htat : ta ≤ t)
    (hnum : i1 * 0.6931471808 + j1 * 1.0986122888 + k1 * 1.6094379126 -
        (i2 * 0.6931471803 + j2 * 1.0986122885 + k2 * 1.6094379123) ≤ ta) : c ≤ a := by
  have h2 := log_nd_le i1 j1 k1 i2 j2 k2
  rw [← hc] at h2
  have hc0 : 0 < c := by rw [hc]; positivity
  rw [← Real.log_le_log_iff hc0 ha]; linarith

lemma cdiff (p d dh pa pb da σa σb sl rl ml : ℝ) (hp : pa ≤ p) (hpb : p ≤ pb) (hpa0 : 0 ≤ pa)
    (hd : da ≤ d) (hdh : d ≤ dh) (hda : 0 ≤ da)
    (hσa : 0 ≤ σa) (hσa2 : pb + dh ≤ σa ^ 2) (hσb : 0 ≤ σb) (hσb2 : pb ≤ σb ^ 2)
    (hsl : 0 < sl) (hsl2 : sl ^ 2 ≤ pa + da) (hrl : 0 < rl) (hrl2 : rl ^ 2 ≤ pa)
    (hml : ml ≤ sl * rl / (sl + rl)) (hσml : 0 ≤ σa + σb - ml) :
    (p + d) ^ ((3 : ℝ) / 2) - p ^ ((3 : ℝ) / 2) ≤ dh * (σa + σb - ml) := by
  have hpp : 0 ≤ p := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hpd : 0 ≤ p + d := by linarith
  rw [rpow32 hpd, rpow32 hpp]
  have hs := Real.sq_sqrt hpd
  have hr := Real.sq_sqrt hpp
  have e1 : (p + d) * sqrt (p + d) = sqrt (p + d) * sqrt (p + d) ^ 2 := by rw [hs]; ring
  have e2 : p * sqrt p = sqrt p * sqrt p ^ 2 := by rw [hr]; ring
  rw [e1, e2]
  have hsa : sqrt (p + d) ≤ σa := sqrt_le_of hσa (by linarith)
  have hrb : sqrt p ≤ σb := sqrt_le_of hσb (by linarith)
  have hsl' : sl ≤ sqrt (p + d) := le_sqrt_of (by linarith)
  have hrl' : rl ≤ sqrt p := le_sqrt_of (by linarith)
  have hrs : sqrt p ≤ sqrt (p + d) := Real.sqrt_le_sqrt (by linarith)
  have := cube_diff (Real.sqrt_nonneg p) hrs hd0 (by rw [hs, hr])
    (by linarith : sqrt (p + d) + sqrt p ≤ σa + σb) hsl hrl hsl' hrl' hml
  calc _ ≤ d * (σa + σb - ml) := this
    _ ≤ dh * (σa + σb - ml) := mul_le_mul_of_nonneg_right hdh hσml

section
variable (t L2 L3 L5 eg ta tb lh mh : ℝ)

lemma FboundL (hL2 : 0.6931471803 < L2) (hL3 : 1.0986122885 < L3) (hL2h : L2 < 0.7) (hL3h : L3 < 1.1)
    (hegl : 0 ≤ eg) (hegh : eg ≤ 1.781081)
    (ht : 15 ≤ t) (hth : t ≤ tb)
    (hl : ∀ p : ℝ, 0 < p → p ≤ tb - 1.7917594688 → log p ≤ lh) :
    0 ≤ F eg (log (t - (L2 + L3))) ∧ F eg (log (t - (L2 + L3))) ≤ 1.781081 * lh + 2.50637 / lh ∧ 2 ≤ lh := by
  set p := t - (L2 + L3) with hpdef
  have hp0 : 13 < p := by linarith
  have hℓh : log p ≤ lh := hl p (by linarith) (by linarith)
  have hℓ2 : 2 ≤ log p := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [exp_two_le]
  clear_value p
  set ℓ := log p
  clear_value ℓ
  refine ⟨by unfold F; positivity, ?_, by linarith⟩
  unfold F
  have h1 : eg * ℓ ≤ 1.781081 * ℓ := mul_le_mul_of_nonneg_right hegh (by linarith)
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

lemma T1L (s1 : ℝ) (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (hegl : 0 ≤ eg) (hegh : eg ≤ 1.781081)
    (ht : 15 ≤ t) (hth : t ≤ tb)
    (hl : ∀ p : ℝ, 0 < p → p ≤ tb - 1.7917594688 → log p ≤ lh)
    (hm : ∀ z : ℝ, 0 < z → z ≤ (tb - 6.4173406) / 2.980829252 → log z ≤ mh) (hmh : 0 ≤ mh)
    (hs1n : 0 ≤ s1)
    (hs1 : 3 * (1.781081 * lh + 2.50637 / lh) * (tb - 9.3981699 + (tb - 0.6931471803) * mh) *
      (0.60428 * (tb - 8.0118755) + 2 * 0.1281) ≤ s1 ^ 2) :
    sqrt 3 * sqrt (F eg (log (t - (L2 + L3)))) *
      sqrt ((t + ((L2 + L3) / 2 - (5 * L2 + 3 * L5) - 2) +
          (t - L2) * log ((t + ((L2 + L3) / 2 - (2 * L2 + L3 + 3 * L5))) / (3 * L2 + 2 - L3))) *
        (0.60428 * (t + ((L2 + L3) / 2 - (3 * L2 + 3 * L5) - 2)) + 2 * 0.1281)) ≤ s1 := by
  obtain ⟨hF0, hFh, hlh2⟩ := FboundL t L2 L3 eg tb lh hL2.1 hL3.1 (by linarith [hL2.2]) (by linarith [hL3.2]) hegl hegh ht hth hl
  obtain ⟨hL2l, hL2h⟩ := hL2; obtain ⟨hL3l, hL3h⟩ := hL3; obtain ⟨hL5l, hL5h⟩ := hL5
  set Fv := F eg (log (t - (L2 + L3)))
  clear_value Fv
  set q := t + ((L2 + L3) / 2 - (2 * L2 + L3 + 3 * L5)) with hqdef
  set L83 := 3 * L2 + 2 - L3 with hL83
  have hL83p : 2.980829252 ≤ L83 := by linarith
  have hq0 : 8 ≤ q := by linarith
  have hqh : q ≤ tb - 6.4173406 := by linarith
  clear_value q L83
  have hratio : q / L83 ≤ (tb - 6.4173406) / 2.980829252 := by
    calc q / L83 ≤ (tb - 6.4173406) / L83 := div_le_div_of_nonneg_right hqh (by linarith)
      _ ≤ (tb - 6.4173406) / 2.980829252 := div_le_div_of_nonneg_left (by linarith) (by norm_num) hL83p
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
  have hAh : A ≤ tb - 9.3981699 + (tb - 0.6931471803) * mh := by rw [hAdef]; linarith
  have hB0 : 0 ≤ B := by rw [hBdef]; linarith
  have hBh : B ≤ 0.60428 * (tb - 8.0118755) + 2 * 0.1281 := by rw [hBdef]; linarith
  clear_value A B
  rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
  apply sqrt_le_of hs1n
  refine le_trans ?_ hs1
  have hAB : A * B ≤ (tb - 9.3981699 + (tb - 0.6931471803) * mh) * (0.60428 * (tb - 8.0118755) + 2 * 0.1281) :=
    mul_le_mul hAh hBh hB0 (by linarith)
  have hFn : 0 ≤ 1.781081 * lh + 2.50637 / lh := by
    have : 0 ≤ 2.50637 / lh := div_nonneg (by norm_num) (by linarith)
    linarith
  have := mul_le_mul hFh hAB (by positivity) hFn
  calc 3 * Fv * (A * B) = 3 * (Fv * (A * B)) := by ring
    _ ≤ 3 * ((1.781081 * lh + 2.50637 / lh) *
      ((tb - 9.3981699 + (tb - 0.6931471803) * mh) * (0.60428 * (tb - 8.0118755) + 2 * 0.1281))) :=
        mul_le_mul_of_nonneg_left this (by norm_num)
    _ = _ := by ring

lemma T2L (a ca σa σb ml sl rl σa8 sl8 ml8 gl : ℝ) (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808)
    (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126)
    (htl : ta ≤ t) (hth : t ≤ tb) (hta : 15 ≤ ta) (hca : ca ≤ a)
    (hσa : 0 ≤ σa) (hσa2 : tb - 1.7917594688 + 4.0794415424 ≤ σa ^ 2)
    (hσb : 0 ≤ σb) (hσb2 : tb - 1.7917594688 ≤ σb ^ 2)
    (hsl : 0 < sl) (hsl2 : sl ^ 2 ≤ ta - 1.7917594696 + 4.0794415409)
    (hrl : 0 < rl) (hrl2 : rl ^ 2 ≤ ta - 1.7917594696)
    (hml : ml ≤ sl * rl / (sl + rl)) (hσml : 0 ≤ σa + σb - ml)
    (hσa8 : 0 ≤ σa8) (hσa82 : tb - 1.7917594688 + 10.902247304 ≤ σa8 ^ 2)
    (hsl8 : 0 < sl8) (hsl82 : sl8 ^ 2 ≤ ta - 1.7917594696 + 10.9022473)
    (hml8 : ml8 ≤ sl8 * rl / (sl8 + rl)) (hσml8 : 0 ≤ σa8 + σb - ml8)
    (hgl : 0 < gl) (hgl2 : gl ^ 2 ≤ ca / (500 * 2.4494898) - 1 / 6) :
    2 * 1.93768 / 3 * (sqrt (3 / 8) * ((t + (2 * L2 - L3 + 2)) ^ ((3 : ℝ) / 2) - (t - (L2 + L3)) ^ ((3 : ℝ) / 2)) +
      1 / (4 * sqrt (a / (500 * sqrt 6) - 1 / 6)) *
        ((t + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2)) ^ ((3 : ℝ) / 2) - (t - (L2 + L3)) ^ ((3 : ℝ) / 2))) ≤
    2 * 1.93768 / 3 * (0.6123725 * 4.0794415424 * (σa + σb - ml) +
      10.902247304 * (σa8 + σb - ml8) / (4 * gl)) := by
  obtain ⟨hL2l, hL2h⟩ := hL2; obtain ⟨hL3l, hL3h⟩ := hL3; obtain ⟨hL5l, hL5h⟩ := hL5
  have e7 : t + (2 * L2 - L3 + 2) = (t - (L2 + L3)) + (3 * L2 + 2) := by ring
  have e8 : t + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2) =
      (t - (L2 + L3)) + (2 + 7 / 2 * L2 + 3 / 2 * L3 + 3 * L5) := by ring
  rw [e7, e8]
  have hpa : ta - 1.7917594696 ≤ t - (L2 + L3) := by linarith
  have hpb : t - (L2 + L3) ≤ tb - 1.7917594688 := by linarith
  have h1 := cdiff (t - (L2 + L3)) (3 * L2 + 2) 4.0794415424 (ta - 1.7917594696) (tb - 1.7917594688)
    4.0794415409 σa σb sl rl ml hpa hpb (by linarith) (by linarith) (by linarith) (by norm_num)
    hσa hσa2 hσb hσb2 hsl hsl2 hrl hrl2 hml hσml
  have h2 := cdiff (t - (L2 + L3)) (2 + 7 / 2 * L2 + 3 / 2 * L3 + 3 * L5) 10.902247304
    (ta - 1.7917594696) (tb - 1.7917594688)
    10.9022473 σa8 σb sl8 rl ml8 hpa hpb (by linarith) (by linarith) (by linarith) (by norm_num)
    hσa8 hσa82 hσb hσb2 hsl8 hsl82 hrl hrl2 hml8 hσml8
  have hp0 : 0 ≤ t - (L2 + L3) := by linarith
  have hx1 : 0 ≤ (t - (L2 + L3) + (3 * L2 + 2)) ^ ((3 : ℝ) / 2) - (t - (L2 + L3)) ^ ((3 : ℝ) / 2) := by
    rw [sub_nonneg]; exact Real.rpow_le_rpow hp0 (by linarith) (by norm_num)
  have hx2 : 0 ≤ (t - (L2 + L3) + (2 + 7 / 2 * L2 + 3 / 2 * L3 + 3 * L5)) ^ ((3 : ℝ) / 2) -
      (t - (L2 + L3)) ^ ((3 : ℝ) / 2) := by
    rw [sub_nonneg]; exact Real.rpow_le_rpow hp0 (by linarith) (by norm_num)
  have hs38 : sqrt (3 / 8) ≤ 0.6123725 := sqrt_le_of (by norm_num) (by norm_num)
  have h6 : sqrt 6 ≤ 2.4494898 := sqrt_le_of (by norm_num) (by norm_num)
  have h6p : 0 < sqrt 6 := by positivity
  have hca0 : 0 < ca := by
    have : 0 < gl ^ 2 := by positivity
    have : 1 / 6 < ca / (500 * 2.4494898) := by linarith
    have : 0 < ca / (500 * 2.4494898) := by linarith
    exact (div_pos_iff_of_pos_right (by norm_num)).1 this
  have hX : gl ^ 2 ≤ a / (500 * sqrt 6) - 1 / 6 := by
    have : ca / (500 * 2.4494898) ≤ a / (500 * sqrt 6) := by
      calc ca / (500 * 2.4494898) ≤ a / (500 * 2.4494898) := div_le_div_of_nonneg_right hca (by norm_num)
        _ ≤ a / (500 * sqrt 6) := div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    linarith
  have hgs : gl ≤ sqrt (a / (500 * sqrt 6) - 1 / 6) := le_sqrt_of hX
  have hg : 1 / (4 * sqrt (a / (500 * sqrt 6) - 1 / 6)) ≤ 1 / (4 * gl) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hg0 : 0 ≤ 1 / (4 * sqrt (a / (500 * sqrt 6) - 1 / 6)) := by positivity
  have k1 := mul_le_mul hs38 h1 hx1 (by norm_num)
  have k2 := mul_le_mul hg h2 hx2 (by positivity)
  have k3 : 1 / (4 * gl) * (10.902247304 * (σa8 + σb - ml8)) = 10.902247304 * (σa8 + σb - ml8) / (4 * gl) := by ring
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  linarith

lemma T3L (a ca yq a3 b3 : ℝ) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888) (htl : ta ≤ t) (hth : t ≤ tb)
    (hta : 15 ≤ ta) (hca : ca ≤ a) (hca0 : 0 < ca)
    (hyq : 0 ≤ yq) (hyq1 : 500 * 2.4494898 / (6 * ca) < 1)
    (hyq2 : 1 ≤ yq ^ 2 * (2 * (1 - 500 * 2.4494898 / (6 * ca))))
    (ha3 : 0 ≤ a3) (ha32 : tb - 1.0986122885 ≤ a3 ^ 2)
    (hb3 : 0 ≤ b3) (hb32 : 1 / (ta - 1.0986122888) ≤ b3 ^ 2) :
    (1.93768 / sqrt (2 * (1 - 500 * sqrt 6 / (6 * a))) * (sqrt (t - L3) + sqrt (1 / (t - L3))) + 3.9086) * sqrt 3 ≤
      (1.93768 * yq * (a3 + b3) + 3.9086) * 1.7320509 := by
  obtain ⟨hL3l, hL3h⟩ := hL3
  have hs3 : sqrt 3 ≤ 1.7320509 := sqrt_le_of (by norm_num) (by norm_num)
  have ha3' : sqrt (t - L3) ≤ a3 := sqrt_le_of ha3 (by linarith)
  have hb3' : sqrt (1 / (t - L3)) ≤ b3 := by
    apply sqrt_le_of hb3
    refine le_trans ?_ hb32
    apply one_div_le_one_div_of_le (by linarith) (by linarith)
  have h6 : sqrt 6 ≤ 2.4494898 := sqrt_le_of (by norm_num) (by norm_num)
  have h6p : 0 < sqrt 6 := by positivity
  have ha0 : 0 < a := by linarith
  have hu : 500 * sqrt 6 / (6 * a) ≤ 500 * 2.4494898 / (6 * ca) := by
    calc 500 * sqrt 6 / (6 * a) ≤ 500 * 2.4494898 / (6 * a) := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  set Y := 2 * (1 - 500 * sqrt 6 / (6 * a)) with hY
  have hY0 : 0 < Y := by rw [hY]; linarith
  have hYb : 1 ≤ yq ^ 2 * Y := le_trans hyq2 (mul_le_mul_of_nonneg_left (by rw [hY]; linarith) (sq_nonneg _))
  have hsY : 1 ≤ yq * sqrt Y := by
    have := Real.sqrt_le_sqrt hYb
    rwa [Real.sqrt_one, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hyq] at this
  have hyY : 1.93768 / sqrt Y ≤ 1.93768 * yq := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hY0)]; nlinarith
  have hS0 : 0 ≤ sqrt (t - L3) + sqrt (1 / (t - L3)) := by positivity
  have := mul_le_mul hyY (by linarith : sqrt (t - L3) + sqrt (1 / (t - L3)) ≤ a3 + b3) hS0 (by positivity)
  apply mul_le_mul (by linarith) hs3 (Real.sqrt_nonneg _) (by positivity)

lemma T4L (k4n : ℝ) (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (hegl : 0 ≤ eg) (hegh : eg ≤ 1.781081)
    (ht : 15 ≤ t) (hth : t ≤ tb)
    (hl : ∀ p : ℝ, 0 < p → p ≤ tb - 1.7917594688 → log p ≤ lh)
    (hk4 : 0 ≤ k4n) (hk42 : 2 * (1.781081 * lh + 2.50637 / lh) * ((tb + 9.1104879) / 2.980829252) ≤ k4n ^ 2) :
    1.93768 * sqrt (2 * F eg (log (t - (L2 + L3)))) *
      sqrt ((t + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2)) / (3 * L2 + 2 - L3)) / sqrt (500 * sqrt 6) ≤
    1.93768 * k4n / 34.99635 := by
  obtain ⟨hF0, hFh, hlh2⟩ := FboundL t L2 L3 eg tb lh hL2.1 hL3.1 (by linarith [hL2.2]) (by linarith [hL3.2]) hegl hegh ht hth hl
  obtain ⟨hL2l, hL2h⟩ := hL2; obtain ⟨hL3l, hL3h⟩ := hL3; obtain ⟨hL5l, hL5h⟩ := hL5
  set Fv := F eg (log (t - (L2 + L3)))
  clear_value Fv
  set L83 := 3 * L2 + 2 - L3 with hL83
  have hL83p : 2.980829252 ≤ L83 := by linarith
  set w := t + (2 + (2 * L2 + 3 * L5) + (L2 + L3) / 2) with hw
  have hw0 : 0 ≤ w := by linarith
  have hwh : w ≤ tb + 9.1104879 := by linarith
  clear_value w L83
  have h6 : (2.4494897 : ℝ) ≤ sqrt 6 := le_sqrt_of (by norm_num)
  have h500 : (34.99635 : ℝ) ≤ sqrt (500 * sqrt 6) := le_sqrt_of (by nlinarith)
  have hQ : w / L83 ≤ (tb + 9.1104879) / 2.980829252 := by
    calc _ ≤ (tb + 9.1104879) / L83 := div_le_div_of_nonneg_right hwh (by linarith)
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith) (by norm_num) hL83p
  have hQ0 : 0 ≤ w / L83 := div_nonneg hw0 (by linarith)
  have hFn : 0 ≤ 1.781081 * lh + 2.50637 / lh := by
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

lemma RboundL (qa : ℝ) (htl : ta ≤ t) (hta : 15 ≤ ta) (hqa : 0 ≤ qa) (hqa2 : qa ^ 2 ≤ 3 * ta) :
    3 * ta * qa ≤ (3 * t) ^ ((3 : ℝ) / 2) := by
  rw [rpow32 (by linarith)]
  exact mul_le_mul (by linarith) (le_sqrt_of (by linarith)) hqa (by linarith)

end

lemma interval_low (t a L2 L3 L5 eg ta tb lh mh s1 σa σb ml sl rl σa8 sl8 ml8 ca gl yq a3 b3 k4n qa : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ht : ta ≤ t ∧ t ≤ tb) (hta : 15 ≤ ta) (hca : ca ≤ a) (hca0 : 0 < ca)
    (hl : ∀ p : ℝ, 0 < p → p ≤ tb - 1.7917594688 → log p ≤ lh)
    (hm : ∀ z : ℝ, 0 < z → z ≤ (tb - 6.4173406) / 2.980829252 → log z ≤ mh) (hmh : 0 ≤ mh)
    (hs1n : 0 ≤ s1)
    (hs1 : 3 * (1.781081 * lh + 2.50637 / lh) * (tb - 9.3981699 + (tb - 0.6931471803) * mh) *
      (0.60428 * (tb - 8.0118755) + 2 * 0.1281) ≤ s1 ^ 2)
    (hσa : 0 ≤ σa) (hσa2 : tb - 1.7917594688 + 4.0794415424 ≤ σa ^ 2)
    (hσb : 0 ≤ σb) (hσb2 : tb - 1.7917594688 ≤ σb ^ 2)
    (hsl : 0 < sl) (hsl2 : sl ^ 2 ≤ ta - 1.7917594696 + 4.0794415409)
    (hrl : 0 < rl) (hrl2 : rl ^ 2 ≤ ta - 1.7917594696)
    (hml : ml ≤ sl * rl / (sl + rl)) (hσml : 0 ≤ σa + σb - ml)
    (hσa8 : 0 ≤ σa8) (hσa82 : tb - 1.7917594688 + 10.902247304 ≤ σa8 ^ 2)
    (hsl8 : 0 < sl8) (hsl82 : sl8 ^ 2 ≤ ta - 1.7917594696 + 10.9022473)
    (hml8 : ml8 ≤ sl8 * rl / (sl8 + rl)) (hσml8 : 0 ≤ σa8 + σb - ml8)
    (hgl : 0 < gl) (hgl2 : gl ^ 2 ≤ ca / (500 * 2.4494898) - 1 / 6)
    (hyq : 0 ≤ yq) (hyq1 : 500 * 2.4494898 / (6 * ca) < 1)
    (hyq2 : 1 ≤ yq ^ 2 * (2 * (1 - 500 * 2.4494898 / (6 * ca))))
    (ha3 : 0 ≤ a3) (ha32 : tb - 1.0986122885 ≤ a3 ^ 2)
    (hb3 : 0 ≤ b3) (hb32 : 1 / (ta - 1.0986122888) ≤ b3 ^ 2)
    (hk4 : 0 ≤ k4n) (hk42 : 2 * (1.781081 * lh + 2.50637 / lh) * ((tb + 9.1104879) / 2.980829252) ≤ k4n ^ 2)
    (hqa : 0 ≤ qa) (hqa2 : qa ^ 2 ≤ 3 * ta)
    (hfin : s1 + 2 * 1.93768 / 3 * (0.6123725 * 4.0794415424 * (σa + σb - ml) +
        10.902247304 * (σa8 + σb - ml8) / (4 * gl)) +
      (1.93768 * yq * (a3 + b3) + 3.9086) * 1.7320509 + 1.93768 * k4n / 34.99635 ≤
        0.24956 * (3 * ta * qa)) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) := by
  have h15 : 15 ≤ t := le_trans hta ht.1
  have h1 := T1L t L2 L3 L5 eg tb lh mh s1 hL2 hL3 hL5 heg.1 heg.2 h15 ht.2 hl hm hmh hs1n hs1
  have h2 := T2L t L2 L3 L5 ta tb a ca σa σb ml sl rl σa8 sl8 ml8 gl hL2 hL3 hL5 ht.1 ht.2 hta hca
    hσa hσa2 hσb hσb2 hsl hsl2 hrl hrl2 hml hσml hσa8 hσa82 hsl8 hsl82 hml8 hσml8 hgl hgl2
  have h3 := T3L t L3 ta tb a ca yq a3 b3 hL3 ht.1 ht.2 hta hca hca0 hyq hyq1 hyq2 ha3 ha32 hb3 hb32
  have h4 := T4L t L2 L3 L5 eg tb lh k4n hL2 hL3 hL5 heg.1 heg.2 h15 ht.2 hl hk4 hk42
  have h5 := RboundL t ta qa ht.1 hta hqa hqa2
  unfold Klow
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

lemma reduce_low (a : ℝ) (ha : 6e6 ≤ a) :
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
    a ^ 2 * √a * Klow (log a) a (log 2) (log 3) (log 5) (rexp eulerMascheroniConstant) := by
  have ha0 : 0 < a := by linarith
  have hr0 : 0 < √a := Real.sqrt_pos.2 ha0
  have h6p : 0 < √6 := by positivity
  have h6u : √6 ≤ 2.4495 := sqrt_le_of (by norm_num) (by norm_num)
  have hXp : 0 < a / (500 * √6) - 1 / 6 := by
    have : 1 / 6 < a / (500 * √6) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hX : a ^ 3 / (500 * √6 * a) - a / 6 = a * (a / (500 * √6) - 1 / 6) := by
    field_simp
  have hsX : 0 < √(a / (500 * √6) - 1 / 6) := Real.sqrt_pos.2 hXp
  have P2b : a ^ 3 / 4 / √(a ^ 3 / (500 * √6 * a) - a / 6) =
      a ^ 2 * √a * (1 / (4 * √(a / (500 * √6) - 1 / 6))) := by
    rw [hX, Real.sqrt_mul ha0.le]
    have e : a ^ 3 = a ^ 2 * √a * √a := by rw [mul_assoc, Real.mul_self_sqrt ha0.le]; ring
    rw [e]; field_simp
  have hq : a / 6 / (a ^ 3 / (500 * √6 * a)) = 500 * √6 / (6 * a) := by
    field_simp
  have hS1 := redS1 a ha0
  have P1 : ∀ X Y : ℝ, 2 * a ^ 3 * X / √(8 * (a / 6)) * Y = a ^ 2 * √a * √3 * X * Y := by
    intro X Y; rw [mul_div_right_comm, hS1]
  rw [P1, redS2 a ha0, redS4 a ha0, P2b, hq, redS3 a ha0]
  simp only [redE1 a ha0, redE3 a ha0, redE5 a ha0, redE2 a ha0, redE7 a ha0, redE8 a ha0, redE4 a ha0,
    redE9 a ha0, redE6 a ha0]
  unfold Klow F
  apply le_of_eq
  ring

lemma lint_0 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.60727 ≤ t ∧ t ≤ 15.6075928) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.60727 15.6075928 2.6258154283 1.1259418525 43.395817239 4.2302807087 3.7169656081 1.9785021343 4.2302425546 3.7169221851 4.9717281337 4.9716956695 2.1268521922
    ((2:ℝ) ^ 22 * 3 ^ 0 * 5 ^ 5 / (2 ^ 0 * 3 ^ 7 * 5 ^ 0)) 69.9520354175 0.7071188233 3.8090655694 0.2625345 9.6640283392 6.8426464178
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 22 0 5 0 7 0 _ a t 15.60727 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 21 0 0 0 5 4 _ rfl (by norm_num))
    (log_upper_q 16 0 2 0 12 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_1 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6075928 ≤ t ∧ t ≤ 15.6079446) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6075928 15.6079446 2.6258409027 1.1259801345 43.398152299 4.2303222896 3.7170129313 1.9785227837 4.2302807083 3.7169656079 4.9717635137 4.9717281331 2.1268723508
    ((2:ℝ) ^ 7 * 3 ^ 1 * 5 ^ 6 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 69.9915188038 0.7071188097 3.8091117484 0.2625315795 9.664128097 6.8427171796
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 7 1 6 0 0 0 _ a t 15.6075928 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 16 0 2 0 12 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_2 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6079446 ≤ t ∧ t ≤ 15.608302) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6079446 15.608302 2.6258667562 1.1260190258 43.4005244221 4.230364532 3.7170610072 1.9785452879 4.2303222892 3.7170129311 4.9717994565 4.9717635131 2.1268943201
    ((2:ℝ) ^ 7 * 3 ^ 1 * 5 ^ 6 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 69.9915188038 0.7071188097 3.8091586619 0.2625283967 9.6642294106 6.8427942976
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 7 1 6 0 0 0 _ a t 15.6079446 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 16 0 2 0 12 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_3 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.608302 ≤ t ∧ t ≤ 15.6086651) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.608302 15.6086651 2.6258930222 1.1260585373 43.4029344171 4.2304074478 3.7171098493 1.9785681501 4.2303645317 3.717061007 4.9718359723 4.9717994559 2.1269166389
    ((2:ℝ) ^ 7 * 3 ^ 1 * 5 ^ 6 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 69.9915188038 0.7071188097 3.8092063231 0.2625251634 9.6643323403 6.8428726423
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 7 1 6 0 0 0 _ a t 15.608302 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 16 0 2 0 12 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_4 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6086651 ≤ t ∧ t ≤ 15.6090579) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6086651 15.6090579 2.6259214365 1.1261012808 43.4055415856 4.2304538733 3.7171626856 1.9785913766 4.2304074474 3.7171098491 4.9718754747 4.9718359717 2.1269393134
    ((2:ℝ) ^ 0 * 3 ^ 9 * 5 ^ 7 / (2 ^ 8 * 3 ^ 0 * 5 ^ 0)) 70.0310244744 0.7071187961 3.809257882 0.2625218787 9.664443689 6.8429522356
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 9 7 8 0 0 _ a t 15.6086651 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 16 0 2 0 12 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_5 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6090579 ≤ t ∧ t ≤ 15.609457) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6090579 15.609457 2.6259503066 1.1261447098 43.4081906175 4.2305010429 3.7172163687 1.9786165026 4.2304538729 3.7171626854 4.9719156103 4.9718754741 2.1269638422
    ((2:ℝ) ^ 0 * 3 ^ 9 * 5 ^ 7 / (2 ^ 8 * 3 ^ 0 * 5 ^ 0)) 70.0310244744 0.7071187961 3.8093102672 0.2625183254 9.6645568237 6.8430383383
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 9 7 8 0 0 _ a t 15.6090579 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 16 0 2 0 12 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_6 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.609457 ≤ t ∧ t ≤ 15.6098793) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.609457 15.6098793 2.6259808549 1.1261906633 43.4109936916 4.230550954 3.7172731715 1.9786420312 4.2305010425 3.7172163685 4.9719580786 4.9719156097 2.126988764
    ((2:ℝ) ^ 30 * 3 ^ 7 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 8)) 70.059029337 0.7071187865 3.8093656968 0.2625147153 9.664676535 6.8431258208
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 30 7 0 0 0 8 _ a t 15.609457 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 16 0 2 0 12 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_7 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6098793 ≤ t ∧ t ≤ 15.6103083) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6098793 15.6103083 2.6260118879 1.126237346 43.4138412955 4.2306016563 3.7173308746 1.9786690435 4.2305509536 3.7172731713 4.9720012204 4.9719580781 2.1270151342
    ((2:ℝ) ^ 30 * 3 ^ 7 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 8)) 70.059029337 0.7071187865 3.809422005 0.2625108955 9.6647981456 6.8432183875
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 30 7 0 0 0 8 _ a t 15.6098793 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 16 0 2 0 12 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_8 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6103083 ≤ t ∧ t ≤ 15.6107442) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6103083 15.6107442 2.62604342 1.1262847794 43.4167347553 4.2306531735 3.717389505 1.9786964839 4.2306016559 3.7173308744 4.9720450557 4.9720012198 2.1270419223
    ((2:ℝ) ^ 30 * 3 ^ 7 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 8)) 70.059029337 0.7071187865 3.8094792179 0.2625070152 9.6649217121 6.8433124216
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 30 7 0 0 0 8 _ a t 15.6103083 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 16 0 2 0 12 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_9 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6107442 ≤ t ∧ t ≤ 15.611187) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6107442 15.611187 2.6260754513 1.1263329637 43.4196740773 4.2307055055 3.7174490624 1.9787243654 4.2306531731 3.7173895048 4.9720895844 4.9720450551 2.127069141
    ((2:ℝ) ^ 30 * 3 ^ 7 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 8)) 70.059029337 0.7071187865 3.8095373357 0.2625030727 9.6650472347 6.8434079667
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 30 7 0 0 0 8 _ a t 15.6107442 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 16 0 2 0 12 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_10 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.611187 ≤ t ∧ t ≤ 15.6116368) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.611187 15.6116368 2.6261079889 1.1263819098 43.4226599274 4.2307586641 3.7175095604 1.9787526877 4.2307055051 3.7174490622 4.9721348167 4.9720895839 2.12709679
    ((2:ℝ) ^ 30 * 3 ^ 7 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 8)) 70.059029337 0.7071187865 3.8095963713 0.262499068 9.6651747416 6.843505023
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 30 7 0 0 0 8 _ a t 15.611187 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 16 0 2 0 12 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_11 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6116368 ≤ t ∧ t ≤ 15.6120938) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6116368 15.6120938 2.6261410473 1.1264316393 43.4256936343 4.230812673 3.7175710258 1.9787814573 4.2307586637 3.7175095602 4.9721807726 4.9721348161 2.1271248756
    ((2:ℝ) ^ 30 * 3 ^ 7 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 8)) 70.059029337 0.7071187865 3.8096563509 0.2624950002 9.6653042894 6.8436036121
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 30 7 0 0 0 8 _ a t 15.6116368 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 16 0 2 0 12 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_12 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6120938 ≤ t ∧ t ≤ 15.6125581) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6120938 15.6125581 2.6261746339 1.1264821194 43.4287752508 4.2308675439 3.7176334719 1.978810687 4.2308126726 3.7175710256 4.9722274622 4.972180772 2.1271534104
    ((2:ℝ) ^ 30 * 3 ^ 7 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 8)) 70.059029337 0.7071187865 3.8097172877 0.2624908674 9.6654359068 6.8437037779
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 30 7 0 0 0 8 _ a t 15.6120938 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_13 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6125581 ≤ t ∧ t ≤ 15.6130299) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6125581 15.6130299 2.6262087629 1.1265334015 43.4319065235 4.2309233004 3.7176969257 1.9788403831 4.2308675435 3.7176334717 4.9722749055 4.9722274616 2.1271824005
    ((2:ℝ) ^ 30 * 3 ^ 7 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 8)) 70.059029337 0.7071187865 3.8097792078 0.2624866689 9.6655696501 6.8438055422
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 30 7 0 0 0 8 _ a t 15.6125581 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_14 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6130299 ≤ t ∧ t ≤ 15.6135093) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6130299 15.6135093 2.6262434417 1.1265855097 43.4350883063 4.2309799543 3.7177614006 1.9788705584 4.2309233 3.7176969255 4.9723231126 4.9722749049 2.1272118583
    ((2:ℝ) ^ 30 * 3 ^ 7 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 8)) 70.059029337 0.7071187865 3.8098421243 0.2624824027 9.6657055479 6.8439089488
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 30 7 0 0 0 8 _ a t 15.6130299 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_15 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6135093 ≤ t ∧ t ≤ 15.6139964) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6135093 15.6139964 2.6262786775 1.1266384548 43.4383212651 4.2310375174 3.7178269098 1.9789012193 4.230979954 3.7177614004 4.9723720934 4.972323112 2.1272417903
    ((2:ℝ) ^ 30 * 3 ^ 7 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 8)) 70.059029337 0.7071187865 3.8099060503 0.262478068 9.6658436284 6.8440140195
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 30 7 0 0 0 8 _ a t 15.6135093 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_16 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6139964 ≤ t ∧ t ≤ 15.6145904) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6139964 15.6145904 2.6263216463 1.1267030194 43.4422638351 4.2311077124 3.7179067944 1.9789323722 4.2310375171 3.7178269096 4.9724318231 4.9723720929 2.1272722024
    ((2:ℝ) ^ 24 * 3 ^ 2 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 2)) 70.2232684989 0.7071187304 3.8099840042 0.2624736639 9.6660120124 6.8441207762
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 24 2 0 0 0 2 _ a t 15.6139964 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_17 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6145904 ≤ t ∧ t ≤ 15.615194) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6145904 15.615194 2.6263653095 1.1267686275 43.4462702337 4.2311790406 3.7179879682 1.9789703613 4.231107712 3.7179067942 4.9724925174 4.9724318225 2.1273092881
    ((2:ℝ) ^ 24 * 3 ^ 2 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 2)) 70.2232684989 0.7071187304 3.8100632163 0.2624682936 9.6661831178 6.8442509597
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 24 2 0 0 0 2 _ a t 15.6145904 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_18 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.615194 ≤ t ∧ t ≤ 15.6158311) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.615194 15.6158311 2.626411396 1.1268378768 43.4504991081 4.2312543263 3.7180736453 1.9790089635 4.2311790403 3.717987968 4.9725565794 4.9724925168 2.1273469724
    ((2:ℝ) ^ 9 * 3 ^ 10 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 1)) 70.2629049683 0.7071187169 3.8101468229 0.2624628368 9.6663637196 6.8443832446
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 9 10 0 0 0 1 _ a t 15.615194 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_19 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6158311 ≤ t ∧ t ≤ 15.6164785) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6158311 15.6164785 2.6264582276 1.1269082457 43.4547964783 4.2313308278 3.7181607055 1.9790497073 4.231254326 3.7180736451 4.9726216763 4.9725565789 2.1273867473
    ((2:ℝ) ^ 9 * 3 ^ 10 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 1)) 70.2629049683 0.7071187169 3.8102317793 0.2624570776 9.6665472412 6.8445228686
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 9 10 0 0 0 1 _ a t 15.6158311 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_20 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6164785 ≤ t ∧ t ≤ 15.6171363) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6164785 15.6171363 2.6265058115 1.126979745 43.459163013 4.2314085567 3.7182491621 1.9790911089 4.2313308274 3.7181607052 4.972687818 4.9726216757 2.1274271643
    ((2:ℝ) ^ 9 * 3 ^ 10 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 1)) 70.2629049683 0.7071187169 3.8103180985 0.2624512256 9.6667337109 6.844664747
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 9 10 0 0 0 1 _ a t 15.6164785 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_21 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6171363 ≤ t ∧ t ≤ 15.6178047) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6171363 15.6178047 2.6265541622 1.1270523964 43.4636000458 4.2314875368 3.718339042 1.9791331747 4.2314085564 3.7182491619 4.9727550247 4.9726878175 2.1274682296
    ((2:ℝ) ^ 9 * 3 ^ 10 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 1)) 70.2629049683 0.7071187169 3.8104058067 0.26244528 9.6669231856 6.8448089016
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 9 10 0 0 0 1 _ a t 15.6171363 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_22 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6178047 ≤ t ∧ t ≤ 15.6184838) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6178047 15.6184838 2.6266032869 1.1271262109 43.4681082486 4.2315677797 3.7184303586 1.9791759174 4.2314875364 3.7183390418 4.9728233063 4.9727550241 2.1275099557
    ((2:ℝ) ^ 9 * 3 ^ 10 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 1)) 70.2629049683 0.7071187169 3.8104949169 0.262439239 9.6671156934 6.844955376
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 9 10 0 0 0 1 _ a t 15.6178047 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_23 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6184838 ≤ t ∧ t ≤ 15.6191738) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6184838 15.6191738 2.6266532001 1.1272012102 43.4726889555 4.231649309 3.7185231385 1.9792193434 4.2315677793 3.7184303584 4.9728926829 4.9728233057 2.1275523487
    ((2:ℝ) ^ 9 * 3 ^ 10 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 1)) 70.2629049683 0.7071187169 3.8105854553 0.2624331017 9.6673112911 6.845104192
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 9 10 0 0 0 1 _ a t 15.6184838 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_24 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6191738 ≤ t ∧ t ≤ 15.6199499) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6191738 15.6199499 2.6267093416 1.1272855681 43.4778414283 4.2317410098 3.718627493 1.9792634653 4.2316493086 3.7185231383 4.9729707153 4.9728926823 2.1275954211
    ((2:ℝ) ^ 18 * 3 ^ 0 * 5 ^ 4 / (2 ^ 0 * 3 ^ 3 * 5 ^ 0)) 70.38789266 0.7071186746 3.8106872887 0.2624268664 9.6675312961 6.8452553933
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 18 0 4 0 3 0 _ a t 15.6191738 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_25 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6199499 ≤ t ∧ t ≤ 15.6207623) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6199499 15.6207623 2.626768109 1.1273738715 43.4832350895 4.2318369976 3.7187367252 1.9793130916 4.2317410094 3.7186274928 4.9730523962 4.9729707148 2.127643867
    ((2:ℝ) ^ 3 * 3 ^ 5 * 5 ^ 5 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 70.4276220428 0.7071186612 3.8107938821 0.2624198536 9.6677615912 6.8454254579
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 3 5 5 0 0 0 _ a t 15.6199499 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_26 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6207623 ≤ t ∧ t ≤ 15.6215877) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6207623 15.6215877 2.6268278167 1.127463588 43.4887152665 4.2319345191 3.7188477021 1.9793650377 4.2318369972 3.718736725 4.9731353828 4.9730523957 2.1276945773
    ((2:ℝ) ^ 3 * 3 ^ 5 * 5 ^ 5 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 70.4276220428 0.7071186612 3.8109021782 0.2624125133 9.6679955715 6.8456034723
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 3 5 5 0 0 0 _ a t 15.6207623 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_27 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6215877 ≤ t ∧ t ≤ 15.6224264) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6215877 15.6224264 2.6268884866 1.1275547502 43.4942839619 4.2320336097 3.7189604638 1.9794178135 4.2319345187 3.7188477019 4.9732197052 4.9731353822 2.1277460975
    ((2:ℝ) ^ 3 * 3 ^ 5 * 5 ^ 5 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 70.4276220428 0.7071186612 3.8110122162 0.2624050562 9.6682333221 6.8457843305
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 3 5 5 0 0 0 _ a t 15.6215877 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 1 0 3 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_28 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6224264 ≤ t ∧ t ≤ 15.6233193) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6224264 15.6233193 2.6269530771 1.1276517217 43.5002116087 4.2321391015 3.7190805089 1.9794714383 4.2320336094 3.7189604636 4.9733094752 4.9732197046 2.1277984464
    ((2:ℝ) ^ 26 * 3 ^ 11 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 9)) 70.4955531922 0.7071186383 3.8111293617 0.2623974796 9.668486437 6.845968098
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 26 11 0 0 0 9 _ a t 15.6224264 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 3 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 0 4 4 14 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_29 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6233193 ≤ t ∧ t ≤ 15.624261) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6233193 15.624261 2.6270211425 1.1277539639 43.5064627724 4.2322503558 3.7192071106 1.9795285268 4.2321391011 3.7190805087 4.9734041496 4.9733094746 2.1278541766
    ((2:ℝ) ^ 12 * 3 ^ 0 * 5 ^ 10 / (2 ^ 0 * 3 ^ 8 * 5 ^ 0)) 70.552902723 0.707118619 3.8112529058 0.2623894141 9.6687533183 6.8461637359
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 12 0 10 0 8 0 _ a t 15.6233193 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 0 4 4 14 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_30 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.624261 ≤ t ∧ t ≤ 15.6252181) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.624261 15.6252181 2.6270902991 1.1278578782 43.512816322 4.2323634265 3.7193357783 1.9795887335 4.2322503554 3.7192071104 4.9735003705 4.9734041491 2.1279129506
    ((2:ℝ) ^ 12 * 3 ^ 0 * 5 ^ 10 / (2 ^ 0 * 3 ^ 8 * 5 ^ 0)) 70.552902723 0.707118619 3.8113784661 0.2623809086 9.6690245375 6.8463700601
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 12 0 10 0 8 0 _ a t 15.624261 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 0 4 4 14 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_31 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6252181 ≤ t ∧ t ≤ 15.6261908) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6252181 15.6261908 2.6271605829 1.1279634861 43.5192737137 4.2324783371 3.7194665386 1.9796499229 4.2323634261 3.7193357781 4.9735981578 4.97350037 2.1279726838
    ((2:ℝ) ^ 12 * 3 ^ 0 * 5 ^ 10 / (2 ^ 0 * 3 ^ 8 * 5 ^ 0)) 70.552902723 0.707118619 3.8115060687 0.2623722648 9.6693001774 6.8465797519
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 12 0 10 0 8 0 _ a t 15.6252181 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 0 4 4 14 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_32 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6261908 ≤ t ∧ t ≤ 15.6271794) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6261908 15.6271794 2.6272320155 1.1280708204 43.5258369558 4.2325951229 3.7195994316 1.9797121075 4.2324783367 3.7194665384 4.9736975416 4.9735981573 2.1280333885
    ((2:ℝ) ^ 12 * 3 ^ 0 * 5 ^ 10 / (2 ^ 0 * 3 ^ 8 * 5 ^ 0)) 70.552902723 0.707118619 3.8116357528 0.262363481 9.6695803229 6.846792855
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 12 0 10 0 8 0 _ a t 15.6261908 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 0 4 4 14 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_33 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6271794 ≤ t ∧ t ≤ 15.6282484) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6271794 15.6282484 2.6273092576 1.1281868839 43.5329343032 4.2327214028 3.7197431271 1.9797753065 4.2325951225 3.7195994314 4.9738050058 4.9736975411 2.1280950834
    ((2:ℝ) ^ 20 * 3 ^ 6 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 3)) 70.6608156264 0.7071185829 3.8117759787 0.2623545546 9.6698832519 6.8470094347
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 20 6 0 0 0 3 _ a t 15.6271794 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 0 4 4 14 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_34 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6282484 ≤ t ∧ t ≤ 15.6293348) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6282484 15.6293348 2.6273877569 1.1283048365 43.5401475288 4.2328497344 3.7198891558 1.979843643 4.2327214025 3.7197431269 4.9739142168 4.9738050052 2.1281617932
    ((2:ℝ) ^ 20 * 3 ^ 6 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 3)) 70.6608156264 0.7071185829 3.8119184818 0.2623449032 9.6701911117 6.8472436206
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 20 6 0 0 0 3 _ a t 15.6282484 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 0 4 4 14 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_35 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6293348 ≤ t ∧ t ≤ 15.6304389) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6293348 15.6304389 2.6274675352 1.1284247108 43.5474786429 4.2329801528 3.7200375578 1.9799130892 4.232849734 3.7198891556 4.9740252046 4.9739142162 2.1282295863
    ((2:ℝ) ^ 20 * 3 ^ 6 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 3)) 70.6608156264 0.7071185829 3.8120633011 0.2623350958 9.6705039874 6.84748161
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 20 6 0 0 0 3 _ a t 15.6293348 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 0 4 4 14 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_36 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6304389 ≤ t ∧ t ≤ 15.6316356) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6304389 15.6316356 2.6275540044 1.1285546389 43.5554250314 4.2331215048 3.7201983995 1.9799836642 4.2329801524 3.7200375576 4.974145498 4.974025204 2.1282984812
    ((2:ℝ) ^ 29 * 3 ^ 0 * 5 ^ 2 / (2 ^ 0 * 3 ^ 7 * 5 ^ 0)) 70.7865110969 0.707118541 3.8122202601 0.2623251298 9.6708431038 6.8477234684
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 29 0 2 0 7 0 _ a t 15.6304389 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 0 4 4 14 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_37 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6316356 ≤ t ∧ t ≤ 15.6328755) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6316356 15.6328755 2.6276435951 1.1286892573 43.5636587387 4.2332679544 3.7203650401 1.9800601554 4.2331215044 3.7201983993 4.974270131 4.9741454975 2.1283731512
    ((2:ℝ) ^ 14 * 3 ^ 1 * 5 ^ 3 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 70.8264654587 0.7071185278 3.8123828784 0.2623143292 9.671194462 6.8479856016
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 14 1 3 0 0 0 _ a t 15.6316356 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 0 4 4 14 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_38 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6328755 ≤ t ∧ t ≤ 15.6341594) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6328755 15.6341594 2.627736365 1.1288285182 43.5721832288 4.2334195958 3.7205375864 1.9801394045 4.2332679541 3.7203650399 4.9743991834 4.9742701304 2.1284505134
    ((2:ℝ) ^ 0 * 3 ^ 9 * 5 ^ 4 / (2 ^ 1 * 3 ^ 0 * 5 ^ 0)) 70.8664423706 0.7071185145 3.8125512602 0.2623031401 9.6715582888 6.848257187
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 9 4 1 0 0 _ a t 15.6328755 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 0 12 5 29 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_39 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6341594 ≤ t ∧ t ≤ 15.6354645) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6341594 15.6354645 2.6278306668 1.1289700556 43.5808486674 4.2335737355 3.7207129736 1.9802214625 4.2334195954 3.7205375862 4.9745303633 4.9743991828 2.1285306173
    ((2:ℝ) ^ 0 * 3 ^ 9 * 5 ^ 4 / (2 ^ 1 * 3 ^ 0 * 5 ^ 0)) 70.8664423706 0.7071185145 3.8127224147 0.2622915554 9.6719281234 6.8485383988
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 9 4 1 0 0 _ a t 15.6341594 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 0 12 5 29 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_40 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6354645 ≤ t ∧ t ≤ 15.636842) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6354645 15.636842 2.6279302 1.1291194449 43.5899953831 4.23373642 3.7208980813 1.9803048717 4.2335737351 3.7207129733 4.9746688167 4.9745303627 2.12861204
    ((2:ℝ) ^ 23 * 3 ^ 0 * 5 ^ 8 / (2 ^ 0 * 3 ^ 12 * 5 ^ 0)) 70.9524555768 0.7071184861 3.8129030557 0.2622797811 9.6723184745 6.8488242421
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 23 0 8 0 12 0 _ a t 15.6354645 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 0 12 5 29 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_41 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.636842 ≤ t ∧ t ≤ 15.6382894) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.636842 15.6382894 2.6280347839 1.1292764147 43.599606861 4.233907353 3.7210925723 1.980392904 4.2337364196 3.7208980811 4.9748142916 4.9746688161 2.1286979757
    ((2:ℝ) ^ 0 * 3 ^ 4 * 5 ^ 10 / (2 ^ 7 * 3 ^ 0 * 5 ^ 0)) 71.0325742206 0.7071184597 3.8130928538 0.2622673552 9.6727286337 6.8491259296
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 4 10 7 0 0 _ a t 15.636842 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 0 12 5 29 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_42 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6382894 ≤ t ∧ t ≤ 15.6397606) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6382894 15.6397606 2.6281410874 1.1294359657 43.6093770373 4.2340810897 3.7212902509 1.9804853991 4.2339073527 3.7210925721 4.9749621542 4.974814291 2.1287882675
    ((2:ℝ) ^ 0 * 3 ^ 4 * 5 ^ 10 / (2 ^ 7 * 3 ^ 0 * 5 ^ 0)) 71.0325742206 0.7071184597 3.8132857632 0.2622543008 9.6731455372 6.8494429116
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 4 10 7 0 0 _ a t 15.6382894 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 0 12 5 29 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_43 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6397606 ≤ t ∧ t ≤ 15.6412963) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6397606 15.6412963 2.6282520515 1.1296025116 43.619576257 4.2342624357 3.7214965849 1.9805794104 4.2340810893 3.7212902507 4.9751164947 4.9749621536 2.1288800392
    ((2:ℝ) ^ 16 * 3 ^ 10 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 4)) 71.1010888393 0.7071184372 3.8134871197 0.2622410337 9.6735807187 6.8497650908
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 16 10 0 0 0 4 _ a t 15.6397606 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 0 12 5 29 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_44 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6412963 ≤ t ∧ t ≤ 15.6428575) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6412963 15.6428575 2.6283648582 1.1297717355 43.6299443359 4.2344467849 3.7217063333 1.9806775383 4.2342624353 3.7214965847 4.9752733931 4.9751164941 2.1289758292
    ((2:ℝ) ^ 16 * 3 ^ 10 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 4)) 71.1010888393 0.7071184372 3.8136918087 0.262227187 9.6740231265 6.8501013788
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 16 10 0 0 0 4 _ a t 15.6412963 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 9 10 0 0 0 10 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_45 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6428575 ≤ t ∧ t ≤ 15.6445188) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6428575 15.6445188 2.6284848977 1.1299517587 43.6409772851 4.2346429453 3.7219295173 1.9807772904 4.2344467845 3.7217063331 4.9754403459 4.9752733925 2.1290732044
    ((2:ℝ) ^ 25 * 3 ^ 0 * 5 ^ 1 / (2 ^ 0 * 3 ^ 3 * 5 ^ 0)) 71.2275674407 0.7071183958 3.8139096098 0.2622131127 9.6744939003 6.8504432338
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 25 0 1 0 3 0 _ a t 15.6428575 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 9 10 0 0 0 10 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_46 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6445188 ≤ t ∧ t ≤ 15.6462312) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6445188 15.6462312 2.6286086295 1.1301373192 43.6523504754 4.2348451299 3.7221595521 1.9808834326 4.2346429449 3.7219295171 4.9756124282 4.9754403453 2.1291768172
    ((2:ℝ) ^ 10 * 3 ^ 5 * 5 ^ 2 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 71.2677707335 0.7071183827 3.8141340973 0.2621981385 9.6749791548 6.8508069889
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 10 5 2 0 0 0 _ a t 15.6445188 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 9 10 0 0 0 10 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_47 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6462312 ≤ t ∧ t ≤ 15.647972) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6462312 15.647972 2.6287344134 1.1303259573 43.6639132047 4.2350506578 3.7223933875 1.9809928334 4.2348451295 3.7221595519 4.9757873584 4.9756124276 2.1292836105
    ((2:ℝ) ^ 10 * 3 ^ 5 * 5 ^ 2 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 71.2677707335 0.7071183827 3.8143622943 0.2621827064 9.6754724574 6.8511819126
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 10 5 2 0 0 0 _ a t 15.6462312 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 9 0 2 _ rfl (by norm_num))
    (log_upper_q 9 10 0 0 0 10 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_48 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.647972 ≤ t ∧ t ≤ 15.6498159) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.647972 15.6498159 2.628867359 1.1305257676 43.6761601668 4.2352683473 3.722641056 1.9811040421 4.2350506574 3.7223933873 4.9759726422 4.9757873578 2.1293921683
    ((2:ℝ) ^ 19 * 3 ^ 0 * 5 ^ 7 / (2 ^ 0 * 3 ^ 8 * 5 ^ 0)) 71.3945458184 0.7071183416 3.8146039915 0.2621670211 9.6759946257 6.8515630333
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 19 0 7 0 8 0 _ a t 15.647972 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 15 0 2 0 10 0 _ rfl (by norm_num))
    (log_upper_q 9 10 0 0 0 10 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_49 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6498159 ≤ t ∧ t ≤ 15.6517375) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6498159 15.6517375 2.6290058705 1.1307339976 43.6889241017 4.2354951982 3.7228991434 1.9812218301 4.235268347 3.7226410558 4.9761657263 4.9759726416 2.1295071482
    ((2:ℝ) ^ 0 * 3 ^ 8 * 5 ^ 9 / (2 ^ 11 * 3 ^ 0 * 5 ^ 0)) 71.4751636322 0.7071183155 3.8148558573 0.26215041 9.6765387535 6.851966703
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 8 9 11 0 0 _ a t 15.6498159 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 15 0 2 0 10 0 _ rfl (by norm_num))
    (log_upper_q 9 10 0 0 0 10 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_50 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6517375 ≤ t ∧ t ≤ 15.653708) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6517375 15.653708 2.6291479067 1.1309474193 43.7020124997 4.2357278092 3.7231637798 1.9813445736 4.2354951978 3.7228991431 4.9763637162 4.9761657257 2.1296269651
    ((2:ℝ) ^ 27 * 3 ^ 6 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 6)) 71.503745956 0.7071183063 3.8151141152 0.2621331022 9.6770967281 6.8523873577
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 27 6 0 0 0 6 _ a t 15.6517375 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 15 0 2 0 10 0 _ rfl (by norm_num))
    (log_upper_q 0 0 9 5 9 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_51 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.653708 ≤ t ∧ t ≤ 15.655712) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.653708 15.655712 2.6292923576 1.1311642255 43.7153211804 4.2359643618 3.7234328961 1.9814704325 4.2357278089 3.7231637796 4.9765650639 4.9763637156 2.1297498226
    ((2:ℝ) ^ 27 * 3 ^ 6 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 6)) 71.503745956 0.7071183063 3.8153767457 0.2621153575 9.6776641888 6.8528186901
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 27 6 0 0 0 6 _ a t 15.653708 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 15 0 2 0 10 0 _ rfl (by norm_num))
    (log_upper_q 0 0 9 5 9 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_52 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.655712 ≤ t ∧ t ≤ 15.6578473) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.655712 15.6578473 2.6294462728 1.1313952367 43.7295031753 4.2362163984 3.7237196231 1.9815984224 4.2359643614 3.7234328959 4.9767795948 4.9765650634 2.12987476
    ((2:ℝ) ^ 21 * 3 ^ 1 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 71.6713717351 0.7071182524 3.8156565637 0.2620973149 9.6782688291 6.8532573277
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 21 1 0 0 0 0 _ a t 15.655712 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 15 0 2 0 10 0 _ rfl (by norm_num))
    (log_upper_q 0 0 9 5 9 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_53 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6578473 ≤ t ∧ t ≤ 15.6600422) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6578473 15.6600422 2.629604484 1.1316326959 43.7440824584 4.2364754542 3.7240143302 1.9817347886 4.236216398 3.7237196229 4.977000104 4.9767795943 2.1300078732
    ((2:ℝ) ^ 6 * 3 ^ 9 * 5 ^ 1 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 71.7118255099 0.7071182395 3.8159441704 0.2620780942 9.6788903461 6.8537246734
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 6 9 1 0 0 0 _ a t 15.6578473 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 15 0 2 0 10 0 _ rfl (by norm_num))
    (log_upper_q 0 0 9 5 9 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_54 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6600422 ≤ t ∧ t ≤ 15.662348) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6600422 15.662348 2.6297706891 1.1318821529 43.759399952 4.2367475821 3.7243239026 1.9818749508 4.2364754538 3.72401433 4.9772317442 4.9770001035 2.1301446914
    ((2:ℝ) ^ 15 * 3 ^ 0 * 5 ^ 6 / (2 ^ 0 * 3 ^ 4 * 5 ^ 0)) 71.8393904527 0.7071181988 3.8162462855 0.2620583414 9.6795432663 6.8542050304
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 15 0 6 0 4 0 _ a t 15.6600422 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 15 0 2 0 10 0 _ rfl (by norm_num))
    (log_upper_q 0 0 9 5 9 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_55 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.662348 ≤ t ∧ t ≤ 15.6647395) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.662348 15.6647395 2.6299430715 1.1321408815 43.7752884581 4.2370298057 3.7246449538 1.9820221836 4.2367475817 3.7243239024 4.9774719824 4.9772317436 2.130288411
    ((2:ℝ) ^ 0 * 3 ^ 12 * 5 ^ 8 / (2 ^ 15 * 3 ^ 0 * 5 ^ 0)) 71.9205105466 0.7071181731 3.8165596041 0.2620375954 9.6802204537 6.8547096218
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 12 8 15 0 0 _ a t 15.662348 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 15 0 2 0 10 0 _ rfl (by norm_num))
    (log_upper_q 0 0 9 5 9 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_56 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6647395 ≤ t ∧ t ≤ 15.6671884) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6647395 15.6671884 2.6301195914 1.1324056573 43.7915578177 4.2373187836 3.724973682 1.9821748765 4.2370298053 3.7246449536 4.9777179747 4.9774719818 2.1304374597
    ((2:ℝ) ^ 23 * 3 ^ 10 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 7)) 71.9492709494 0.707118164 3.8168804162 0.2620160836 9.6809138951 6.8552329282
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 23 10 0 0 0 7 _ a t 15.6647395 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 15 0 2 0 10 0 _ rfl (by norm_num))
    (log_upper_q 0 0 10 20 1 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_57 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6671884 ≤ t ∧ t ≤ 15.6697759) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6671884 15.6697759 2.6303061018 1.1326852749 43.8087479211 4.2376240954 3.7253209837 1.9823312215 4.2373187832 3.7249736818 4.9779778762 4.9777179741 2.1305900728
    ((2:ℝ) ^ 17 * 3 ^ 5 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 1)) 72.1179411021 0.7071181108 3.817219356 0.2619940609 9.6816465833 6.8557687533
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 17 5 0 0 0 1 _ a t 15.6671884 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 15 0 2 0 10 0 _ rfl (by norm_num))
    (log_upper_q 0 0 10 20 1 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_58 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6697759 ≤ t ∧ t ≤ 15.6724078) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6697759 15.6724078 2.6304958125 1.1329696904 43.8262350779 4.2379346236 3.7256742117 1.9824964012 4.237624095 3.7253209835 4.9782422235 4.9779778756 2.1307513088
    ((2:ℝ) ^ 17 * 3 ^ 5 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 1)) 72.1179411021 0.7071181108 3.8175640809 0.2619707978 9.682391844 6.856334859
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 17 5 0 0 0 1 _ a t 15.6697759 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 15 0 2 0 10 0 _ rfl (by norm_num))
    (log_upper_q 0 0 10 20 1 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_59 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6724078 ≤ t ∧ t ≤ 15.6751814) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6724078 15.6751814 2.6306955399 1.1332693803 43.844664378 4.2382618459 3.726046421 1.9826644004 4.2379346232 3.7256742115 4.9785207879 4.9782422229 2.1309152963
    ((2:ℝ) ^ 11 * 3 ^ 0 * 5 ^ 5 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 72.2870066416 0.7071180579 3.8179273319 0.261947142 9.6831769892 6.8569106308
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 11 0 5 0 0 0 _ a t 15.6724078 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 0 3 0 2 0 _ rfl (by norm_num))
    (log_upper_q 18 0 0 0 3 5 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_60 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6751814 ≤ t ∧ t ≤ 15.6780263) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6751814 15.6780263 2.6309003727 1.1335765679 43.863566784 4.2385974536 3.72642816 1.9828414285 4.2382618455 3.7260464208 4.9788064971 4.9785207873 2.1310880962
    ((2:ℝ) ^ 0 * 3 ^ 8 * 5 ^ 6 / (2 ^ 4 * 3 ^ 0 * 5 ^ 0)) 72.3278078794 0.7071180452 3.818299885 0.2619222194 9.6839822829 6.8575173495
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 8 6 4 0 0 _ a t 15.6751814 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 0 3 0 2 0 _ rfl (by norm_num))
    (log_upper_q 18 0 0 0 3 5 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_61 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6780263 ≤ t ∧ t ≤ 15.6809205) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6780263 15.6809205 2.6311087551 1.1338890789 43.8827992736 4.23893885 3.7268164741 1.9830229901 4.2385974533 3.7264281598 4.9790971406 4.9788064965 2.1312653206
    ((2:ℝ) ^ 0 * 3 ^ 8 * 5 ^ 6 / (2 ^ 4 * 3 ^ 0 * 5 ^ 0)) 72.3278078794 0.7071180452 3.8186788569 0.2618966635 9.6848015319 6.8581396092
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 8 6 4 0 0 _ a t 15.6780263 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 0 3 0 2 0 _ rfl (by norm_num))
    (log_upper_q 18 0 0 0 3 5 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_62 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6809205 ≤ t ∧ t ≤ 15.6840005) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6809205 15.6840005 2.6313305151 1.1342216098 43.9032686272 4.2393021329 3.7272296725 1.9832076802 4.2389388496 3.7268164739 4.979406424 4.97909714 2.1314455977
    ((2:ℝ) ^ 13 * 3 ^ 9 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 2)) 72.5672927702 0.7071179709 3.8190821164 0.2618706725 9.6856733748 6.8587725942
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 13 9 0 0 0 2 _ a t 15.6809205 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 0 3 0 2 0 _ rfl (by norm_num))
    (log_upper_q 3 5 0 0 0 4 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_63 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6840005 ≤ t ∧ t ≤ 15.6872072) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6840005 15.6872072 2.6315613975 1.1345674735 43.9245781772 4.2396803269 3.7276598197 1.9834042071 4.2393021325 3.7272296723 4.9797284098 4.9794064235 2.1316374278
    ((2:ℝ) ^ 22 * 3 ^ 0 * 5 ^ 3 / (2 ^ 0 * 3 ^ 4 * 5 ^ 0)) 72.6963793672 0.7071179312 3.8195019193 0.2618430214 9.6865810825 6.8594461511
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 22 0 3 0 4 0 _ a t 15.6840005 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 0 3 0 2 0 _ rfl (by norm_num))
    (log_upper_q 3 5 0 0 0 4 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_64 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6872072 ≤ t ∧ t ≤ 15.6905326) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6872072 15.6905326 2.6318006647 1.1349261398 43.9466789243 4.2400724845 3.728105837 1.9836087967 4.2396803265 3.7276598195 4.9800622924 4.9797284093 2.1318371267
    ((2:ℝ) ^ 30 * 3 ^ 10 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 10)) 72.8075705701 0.7071178972 3.8199372131 0.2618142421 9.6875221934 6.8601473453
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 30 10 0 0 0 10 _ a t 15.6872072 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 6 4 15 0 0 _ rfl (by norm_num))
    (log_upper_q 3 5 0 0 0 4 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_65 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6905326 ≤ t ∧ t ≤ 15.6939725) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6905326 15.6939725 2.6320480581 1.1352971557 43.9695435472 4.2404781068 3.7285671553 1.9838209362 4.2400724842 3.7281058368 4.9804076475 4.9800622918 2.1320441938
    ((2:ℝ) ^ 1 * 3 ^ 0 * 5 ^ 10 / (2 ^ 0 * 3 ^ 1 * 5 ^ 0)) 72.9079293212 0.7071178666 3.8203874426 0.2617844076 9.6884955722 6.8608744194
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 1 0 10 0 1 0 _ a t 15.6905326 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 6 4 15 0 0 _ rfl (by norm_num))
    (log_upper_q 3 5 0 0 0 4 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_66 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.6939725 ≤ t ∧ t ≤ 15.697512) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.6939725 15.697512 2.6323026147 1.1356789141 43.9930739411 4.240895433 3.7290417712 1.9840403549 4.2404781064 3.7285671551 4.9807629773 4.980407647 2.1322583649
    ((2:ℝ) ^ 24 * 3 ^ 5 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 4)) 72.9782526997 0.7071178453 3.8208506529 0.2617535565 9.6894971349 6.8616264471
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 24 5 0 0 0 4 _ a t 15.6939725 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 6 4 15 0 0 _ rfl (by norm_num))
    (log_upper_q 3 5 0 0 0 4 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_67 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.697512 ≤ t ∧ t ≤ 15.7012317) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.697512 15.7012317 2.632570131 1.1360801082 44.0178063821 4.2413339616 3.7295404853 1.9842661003 4.2408954327 3.729041771 4.9811363699 4.9807629767 2.1324787098
    ((2:ℝ) ^ 3 * 3 ^ 8 * 5 ^ 3 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 73.190622867 0.7071177812 3.8213373852 0.2617218235 9.6905496886 6.8624001632
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 3 8 3 0 0 0 _ a t 15.697512 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 6 4 15 0 0 _ rfl (by norm_num))
    (log_upper_q 3 5 0 0 0 4 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_68 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7012317 ≤ t ∧ t ≤ 15.7050886) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7012317 15.7050886 2.6328475146 1.1364961003 44.0434554983 4.2417886173 3.7300575239 1.9845033096 4.2413339613 3.7295404851 4.9815235055 4.9811363693 2.132710243
    ((2:ℝ) ^ 12 * 3 ^ 0 * 5 ^ 8 / (2 ^ 0 * 3 ^ 5 * 5 ^ 0)) 73.3208182072 0.7071177421 3.8218420051 0.2616884874 9.6916410658 6.863213176
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 12 0 8 0 5 0 _ a t 15.7012317 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 6 4 15 0 0 _ rfl (by norm_num))
    (log_upper_q 3 5 0 0 0 4 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_69 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7050886 ≤ t ∧ t ≤ 15.7090773) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7050886 15.7090773 2.6331343771 1.1369249027 44.0699659644 4.2422587585 3.7305921556 1.9847492369 4.2417886169 3.7300575237 4.9819238388 4.9815235049 2.1329502839
    ((2:ℝ) ^ 20 * 3 ^ 9 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 5)) 73.4329644473 0.7071177087 3.822363799 0.2616539352 9.6927697386 6.8640560749
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 20 9 0 0 0 5 _ a t 15.7050886 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 6 4 15 0 0 _ rfl (by norm_num))
    (log_upper_q 12 0 1 0 8 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_70 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7090773 ≤ t ∧ t ≤ 15.7132564) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7090773 15.7132564 2.6334344453 1.1373740469 44.0977425599 4.2427512859 3.7311522257 1.9850035346 4.2422587581 3.7305921554 4.9823432475 4.9819238382 2.1331984932
    ((2:ℝ) ^ 0 * 3 ^ 12 * 5 ^ 2 / (2 ^ 1 * 3 ^ 0 * 5 ^ 0)) 73.6466577649 0.7071176454 3.8229104243 0.2616182166 9.6939516941 6.8649276689
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 12 2 1 0 0 _ a t 15.7090773 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 8 12 0 0 0 10 _ rfl (by norm_num))
    (log_upper_q 12 0 1 0 8 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_71 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7132564 ≤ t ∧ t ≤ 15.7175834) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7132564 15.7175834 2.6337450385 1.1378390864 44.1265072129 4.2432611838 3.7317320284 1.9852699345 4.2427512855 3.7311522255 4.982777462 4.9823432469 2.133458513
    ((2:ℝ) ^ 8 * 3 ^ 0 * 5 ^ 7 / (2 ^ 0 * 3 ^ 1 * 5 ^ 0)) 73.7776642738 0.7071176068 3.8234763125 0.2615808087 9.6951753645 6.8658407496
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 8 0 7 0 1 0 _ a t 15.7132564 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 8 12 0 0 0 10 _ rfl (by norm_num))
    (log_upper_q 12 0 1 0 8 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_72 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7175834 ≤ t ∧ t ≤ 15.722012) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7175834 15.722012 2.6340629245 1.1383150453 44.1559531296 4.2437829909 3.7323253518 1.9855457229 4.2432611834 3.7317320282 4.9832218329 4.9827774614 2.1337276945
    ((2:ℝ) ^ 0 * 3 ^ 7 * 5 ^ 8 / (2 ^ 7 * 3 ^ 0 * 5 ^ 0)) 73.8193068362 0.7071175946 3.8240554013 0.2615420938 9.6964277675 6.8667860167
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 7 8 7 0 0 _ a t 15.7175834 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 8 12 0 0 0 10 _ rfl (by norm_num))
    (log_upper_q 12 0 1 0 8 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_73 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.722012 ≤ t ∧ t ≤ 15.7266542) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.722012 15.7266542 2.6343961429 1.1388139606 44.1868256398 4.2443298969 3.7329471911 1.9858279455 4.2437829905 3.7323253516 4.9836875941 4.9832218323 2.1340031537
    ((2:ℝ) ^ 10 * 3 ^ 8 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 74.0637299241 0.7071175233 3.8246623265 0.2615024876 9.697740577 6.8677533444
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 10 8 0 0 0 0 _ a t 15.722012 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 8 12 0 0 0 10 _ rfl (by norm_num))
    (log_upper_q 12 0 1 0 8 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_74 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7266542 ≤ t ∧ t ≤ 15.7314982) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7266542 15.7314982 2.6347438464 1.1393340371 44.2190396732 4.2449005023 3.7335959518 1.986123735 4.2443298966 3.7329471909 4.9841735559 4.9836875935 2.1342918526
    ((2:ℝ) ^ 0 * 3 ^ 11 * 5 ^ 7 / (2 ^ 11 * 3 ^ 0 * 5 ^ 0)) 74.2792586856 0.7071174611 3.8252955326 0.2614609905 9.6991104555 6.8687671819
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 11 7 11 0 0 _ a t 15.7266542 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 8 12 0 0 0 10 _ rfl (by norm_num))
    (log_upper_q 0 0 2 3 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_75 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7314982 ≤ t ∧ t ≤ 15.7364474) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7314982 15.7364474 2.6350988733 1.1398653469 44.2519584929 4.2454834205 3.7342586857 1.9864323336 4.2449005019 3.7335959516 4.9846700227 4.9841735554 2.1345930508
    ((2:ℝ) ^ 27 * 3 ^ 9 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 8)) 74.308962272 0.7071174526 3.8259423822 0.2614177105 9.7005098069 6.8698249322
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 27 9 0 0 0 8 _ a t 15.7314982 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 0 9 6 7 0 _ rfl (by norm_num))
    (log_upper_q 0 0 2 3 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_76 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7364474 ≤ t ∧ t ≤ 15.7416757) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7364474 15.7416757 2.6354735522 1.1404261414 44.2867329069 4.2460991244 3.7349586653 1.9867475823 4.2454834202 3.7342586855 4.9851944331 4.9846700222 2.134900737
    ((2:ℝ) ^ 15 * 3 ^ 0 * 5 ^ 4 / (2 ^ 0 * 3 ^ 1 * 5 ^ 0)) 74.6577738457 0.7071173531 3.8266255908 0.2613735128 9.7019876218 6.8709054861
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 15 0 4 0 1 0 _ a t 15.7364474 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 0 9 6 7 0 _ rfl (by norm_num))
    (log_upper_q 0 8 3 18 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_77 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7416757 ≤ t ∧ t ≤ 15.7470947) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7416757 15.7470947 2.6358618973 1.1410072294 44.3227821142 4.2467371915 3.735684038 1.9870805518 4.246099124 3.7349586651 4.9857379129 4.9851944325 2.1352257161
    ((2:ℝ) ^ 9 * 3 ^ 0 * 5 ^ 10 / (2 ^ 0 * 3 ^ 6 * 5 ^ 0)) 74.8327931211 0.7071173037 3.8273335904 0.261326847 9.7035193398 6.8720467911
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 9 0 10 0 6 0 _ a t 15.7416757 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 0 9 6 7 0 _ rfl (by norm_num))
    (log_upper_q 0 8 3 18 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_78 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7470947 ≤ t ∧ t ≤ 15.7526752) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7470947 15.7526752 2.6362618161 1.1416056353 44.3599149325 4.2473941746 3.7364308814 1.9874256046 4.2467371912 3.7356840378 4.9862975278 4.9857379123 2.1355624853
    ((2:ℝ) ^ 17 * 3 ^ 8 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 3)) 74.9472518272 0.7071172716 3.8280625533 0.2612785054 9.7050967072 6.8732295247
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 17 8 0 0 0 3 _ a t 15.7470947 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 0 9 6 7 0 _ rfl (by norm_num))
    (log_upper_q 0 8 3 18 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_79 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7526752 ≤ t ∧ t ≤ 15.7585228) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7526752 15.7585228 2.6366804909 1.1422326828 44.3988329641 4.2480824938 3.737213311 1.9877808753 4.2473941742 3.7364308812 4.9868838603 4.9862975272 2.1359092237
    ((2:ℝ) ^ 20 * 3 ^ 0 * 5 ^ 8 / (2 ^ 0 * 3 ^ 10 * 5 ^ 0)) 75.2565821358 0.7071171855 3.8288262577 0.2612287512 9.7067491023 6.8744472941
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 20 0 8 0 10 0 _ a t 15.7526752 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 1 10 21 0 0 _ rfl (by norm_num))
    (log_upper_q 0 8 3 18 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_80 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7585228 ≤ t ∧ t ≤ 15.7645654) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7585228 15.7645654 2.637113037 1.1428787243 44.4390319177 4.2487936493 3.7380216601 1.9881530789 4.2480824934 3.7372133107 4.9874896727 4.9868838597 2.1362724847
    ((2:ℝ) ^ 13 * 3 ^ 12 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 4)) 75.4142312281 0.7071171421 3.8296152694 0.261176646 9.7084564899 6.8757231183
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 13 12 0 0 0 4 _ a t 15.7585228 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 1 10 21 0 0 _ rfl (by norm_num))
    (log_upper_q 0 0 8 9 5 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_81 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7645654 ≤ t ∧ t ≤ 15.770817) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7645654 15.770817 2.6375603338 1.1435467148 44.4806260234 4.2495292768 3.7388577843 1.9885376178 4.2487936489 3.7380216599 4.9881163615 4.9874896722 2.1366477807
    ((2:ℝ) ^ 7 * 3 ^ 7 * 5 ^ 2 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 75.5910237516 0.7071170936 3.8304314002 0.2611228361 9.7102226759 6.8770412387
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 7 7 2 0 0 0 _ a t 15.7645654 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 17 0 0 0 1 5 _ rfl (by norm_num))
    (log_upper_q 0 0 8 9 5 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_82 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.770817 ≤ t ∧ t ≤ 15.7773192) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.770817 15.7773192 2.6380254074 1.1442414821 44.5238990666 4.2502942573 3.7397272269 1.988935375 4.2495292764 3.7388577841 4.988768088 4.9881163609 2.137035973
    ((2:ℝ) ^ 24 * 3 ^ 8 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 6)) 75.8413128169 0.7071170257 3.8312800618 0.2610671999 9.7120594737 6.8784046842
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 24 8 0 0 0 6 _ a t 15.770817 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 17 0 0 0 1 5 _ rfl (by norm_num))
    (log_upper_q 0 0 8 9 5 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_83 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7773192 ≤ t ∧ t ≤ 15.7841309) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7773192 15.7841309 2.6385123354 1.1449689631 44.5692388538 4.2510955028 3.7406378375 1.9893489882 4.250294257 3.7397272267 4.9894507449 4.9887680874 2.1374396356
    ((2:ℝ) ^ 12 * 3 ^ 0 * 5 ^ 6 / (2 ^ 0 * 3 ^ 2 * 5 ^ 0)) 76.1973169247 0.7071169302 3.8321689175 0.2610093713 9.7139833565 6.8798224977
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 12 0 6 0 2 0 _ a t 15.7773192 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 2 7 0 0 0 4 _ rfl (by norm_num))
    (log_upper_q 29 0 0 0 7 7 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_84 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7841309 ≤ t ∧ t ≤ 15.7912046) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7841309 15.7912046 2.6390177152 1.1457239129 44.6163284735 4.251927407 3.7415832386 1.9897821924 4.2510955024 3.7406378373 4.9901595601 4.9894507443 2.137862413
    ((2:ℝ) ^ 29 * 3 ^ 0 * 5 ^ 0 / (2 ^ 0 * 3 ^ 1 * 5 ^ 2)) 76.4496133679 0.7071168633 3.8330917432 0.2609488313 9.7159808997 6.8813074847
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 29 0 0 0 1 2 _ a t 15.7841309 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 2 7 0 0 0 4 _ rfl (by norm_num))
    (log_upper_q 14 1 0 0 0 6 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_85 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7912046 ≤ t ∧ t ≤ 15.7985521) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7912046 15.7985521 2.6395426566 1.1465074893 44.6652482276 4.2527913391 3.7425649803 1.9902319546 4.2519274066 3.7415832384 4.9908957048 4.9901595596 2.1383013445
    ((2:ℝ) ^ 0 * 3 ^ 10 * 5 ^ 6 / (2 ^ 7 * 3 ^ 0 * 5 ^ 0)) 76.7153609132 0.7071167936 3.8340500534 0.2608860072 9.7180557614 6.8828492501
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 10 6 7 0 0 _ a t 15.7912046 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 2 7 0 0 0 4 _ rfl (by norm_num))
    (log_upper_q 14 1 0 0 0 6 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_86 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.7985521 ≤ t ∧ t ≤ 15.8061732) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.7985521 15.8061732 2.6400871453 1.1473194402 44.7159953018 4.2536872563 3.7435830072 1.9906990129 4.2527913387 3.7425649801 4.9916591466 4.9908957042 2.1387571498
    ((2:ℝ) ^ 10 * 3 ^ 11 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 2)) 76.9693725506 0.7071167276 3.8350437953 0.2608207995 9.720207885 6.8844503266
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 10 11 0 0 0 2 _ a t 15.7985521 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 2 7 0 0 0 4 _ rfl (by norm_num))
    (log_upper_q 0 9 0 1 0 5 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_87 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.8061732 ≤ t ∧ t ≤ 15.8141042) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.8061732 15.8141042 2.6406536108 1.1481642902 44.7688218319 4.2546194041 3.7446421366 1.9911833419 4.2536872559 3.743583007 4.9924535086 4.991659146 2.1392298036
    ((2:ℝ) ^ 13 * 3 ^ 0 * 5 ^ 9 / (2 ^ 0 * 3 ^ 7 * 5 ^ 0)) 77.2870482843 0.707116646 3.8360776728 0.2607532152 9.7224473211 6.8861106293
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 13 0 9 0 7 0 _ a t 15.8061732 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 11 0 1 0 6 0 _ rfl (by norm_num))
    (log_upper_q 0 9 0 1 0 5 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_88 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.8141042 ≤ t ∧ t ≤ 15.8223451) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.8141042 15.8223451 2.641240292 1.1490405711 44.8236991881 4.2555877589 3.7457423338 1.9916872343 4.2546194038 3.7446421364 4.9932787761 4.992453508 2.1397215425
    ((2:ℝ) ^ 15 * 3 ^ 2 * 5 ^ 2 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 77.5867204138 0.70711657 3.8371516535 0.2606829385 9.7247719157 6.8878380207
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 15 2 2 0 0 0 _ a t 15.8141042 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 11 0 1 0 6 0 _ rfl (by norm_num))
    (log_upper_q 23 0 0 0 12 1 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_89 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.8223451 ≤ t ∧ t ≤ 15.8309022) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.8223451 15.8309022 2.641849484 1.1499499077 44.8806956005 4.256593036 3.7468844033 1.9922106747 4.2555877586 3.7457423336 4.9941355644 4.9932787755 2.1402323508
    ((2:ℝ) ^ 17 * 3 ^ 11 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 5)) 77.8875544249 0.7071164945 3.8382665243 0.260609976 9.7271857033 6.8896324502
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 17 11 0 0 0 5 _ a t 15.8223451 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 11 0 1 0 6 0 _ rfl (by norm_num))
    (log_upper_q 23 0 0 0 12 1 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_90 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.8309022 ≤ t ∧ t ≤ 15.8398136) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.8309022 15.8398136 2.6424838991 1.1508960631 44.9400633369 4.2576396834 3.7480733893 1.9927540469 4.2565930356 3.7468844031 4.9950276712 4.9941355638 2.1407626022
    ((2:ℝ) ^ 5 * 3 ^ 1 * 5 ^ 7 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 78.2531631772 0.7071164039 3.8394272114 0.2605342787 9.7296994309 6.8914952368
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 5 1 7 0 0 0 _ a t 15.8309022 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 11 0 1 0 6 0 _ rfl (by norm_num))
    (log_upper_q 8 0 0 0 4 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_91 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.8398136 ≤ t ∧ t ≤ 15.8490563) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.8398136 15.8490563 2.6431416785 1.1518764892 45.0016491266 4.2587249705 3.74930618 1.9933197521 4.2576396831 3.7480733891 4.9959527756 4.9950276706 2.141314639
    ((2:ℝ) ^ 7 * 3 ^ 10 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 78.5565811049 0.7071163297 3.8406306789 0.2604555172 9.7323063397 6.8934346156
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 7 10 0 0 0 0 _ a t 15.8398136 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 2 2 4 0 0 _ rfl (by norm_num))
    (log_upper_q 0 4 1 7 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_92 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.8490563 ≤ t ∧ t ≤ 15.8586169) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.8490563 15.8586169 2.6438215434 1.1528896503 45.0653628739 4.2598472947 3.7505809459 1.9939063109 4.2587249701 3.7493061798 4.9969095185 4.995952775 2.1418870167
    ((2:ℝ) ^ 24 * 3 ^ 11 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 8)) 78.8166888515 0.7071162668 3.8418751427 0.2603739031 9.7350022519 6.8954455186
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 24 11 0 0 0 8 _ a t 15.8490563 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 2 2 4 0 0 _ rfl (by norm_num))
    (log_upper_q 0 12 2 22 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_93 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.8586169 ≤ t ∧ t ≤ 15.8686216) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.8586169 15.8686216 2.6445324785 1.1539492255 45.1320532643 4.2610214355 3.7519144622 1.9945128543 4.2598472943 3.7505809457 4.997910507 4.9969095179 2.1424788861
    ((2:ℝ) ^ 21 * 3 ^ 0 * 5 ^ 9 / (2 ^ 0 * 3 ^ 12 * 5 ^ 0)) 79.3275195449 0.7071161451 3.8431769816 0.2602895625 9.7378227659 6.8975249691
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 21 0 9 0 12 0 _ a t 15.8586169 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 10 3 19 0 0 _ rfl (by norm_num))
    (log_upper_q 0 12 2 22 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_94 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.8686216 ≤ t ∧ t ≤ 15.8790058) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.8686216 15.8790058 2.6452700776 1.1550469281 45.2012737346 4.262239772 3.7532980606 1.9951473655 4.2610214352 3.751914462 4.9989492532 4.9979105064 2.1430980364
    ((2:ℝ) ^ 8 * 3 ^ 5 * 5 ^ 3 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 79.6800514452 0.7071160624 3.8445277359 0.260201392 9.7407498947 6.8997003413
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 8 5 3 0 0 0 _ a t 15.8686216 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 10 3 19 0 0 _ rfl (by norm_num))
    (log_upper_q 2 0 6 0 9 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_95 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.8790058 ≤ t ∧ t ≤ 15.8898444) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.8790058 15.8898444 2.6460394993 1.1561917961 45.2735424855 4.2635110501 3.7547416598 1.9958057217 4.2622397716 3.7532980604 5.0000332235 4.9989492526 2.1437404432
    ((2:ℝ) ^ 4 * 3 ^ 9 * 5 ^ 2 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 80.1765181592 0.7071159478 3.8459370915 0.2601099716 9.7438045529 6.9019575049
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 4 9 2 0 0 0 _ a t 15.8790058 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 5 0 7 0 11 0 _ rfl (by norm_num))
    (log_upper_q 0 0 7 13 1 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_96 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.8898444 ≤ t ∧ t ≤ 15.9011071) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.8898444 15.9011071 2.6468375607 1.1573800217 45.3486471325 4.2648316701 3.7562411573 1.9964926443 4.2635110497 3.7547416596 5.0011593592 5.0000332229 2.1444107122
    ((2:ℝ) ^ 30 * 3 ^ 0 * 5 ^ 0 / (2 ^ 0 * 3 ^ 3 * 5 ^ 1)) 80.5850830611 0.7071158551 3.8474010464 0.2600146535 9.746976936 6.9043126522
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 30 0 0 0 3 1 _ a t 15.8898444 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 5 0 7 0 11 0 _ rfl (by norm_num))
    (log_upper_q 25 0 0 0 3 8 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_97 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.9011071 ≤ t ∧ t ≤ 15.9127448) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.9011071 15.9127448 2.6476621586 1.1586063925 45.4262715837 4.2661958317 3.7577899531 1.9972061832 4.2648316697 3.7562411571 5.0023227241 5.0011593586 2.1451069392
    ((2:ℝ) ^ 0 * 3 ^ 8 * 5 ^ 7 / (2 ^ 6 * 3 ^ 0 * 5 ^ 0)) 80.8652051717 0.7071157923 3.8489131598 0.2599157166 9.7502548986 6.9067591025
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 8 7 6 0 0 _ a t 15.9011071 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 0 8 10 3 0 _ rfl (by norm_num))
    (log_upper_q 10 5 0 0 0 7 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_98 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.9127448 ≤ t ∧ t ≤ 15.9249114) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.9127448 15.9249114 2.6485232969 1.1598878846 45.5074527462 4.2676215242 3.759408455 1.9979431996 4.2661958313 3.7577899529 5.0035386714 5.0023227235 2.1458260602
    ((2:ℝ) ^ 14 * 3 ^ 0 * 5 ^ 10 / (2 ^ 0 * 3 ^ 9 * 5 ^ 0)) 81.4678157254 0.7071156595 3.8504933595 0.2598136042 9.7536806844 6.9092860991
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 14 0 10 0 9 0 _ a t 15.9127448 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 0 8 10 3 0 _ rfl (by norm_num))
    (log_upper_q 10 5 0 0 0 7 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_99 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.9249114 ≤ t ∧ t ≤ 15.9375991) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.9249114 15.9375991 2.6494205753 1.1612207951 45.5921037874 4.2691077726 3.7610955361 1.9987134072 4.2676215239 3.7594084548 5.0048063834 5.0035386708 2.1465775512
    ((2:ℝ) ^ 0 * 3 ^ 3 * 5 ^ 10 / (2 ^ 5 * 3 ^ 0 * 5 ^ 0)) 82.0216903595 0.70711554 3.8521405493 0.2597069796 9.7572522819 6.9119269527
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 3 10 5 0 0 _ a t 15.9249114 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 5 9 25 0 0 _ rfl (by norm_num))
    (log_upper_q 19 0 0 0 8 2 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_100 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.9375991 ≤ t ∧ t ≤ 15.9507999) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.9375991 15.9507999 2.6503533508 1.1626062575 45.6802049181 4.2706535769 3.7628500411 1.9995162722 4.2691077722 3.7610955359 5.006125022 5.0048063829 2.1473608898
    ((2:ℝ) ^ 0 * 3 ^ 7 * 5 ^ 9 / (2 ^ 9 * 3 ^ 0 * 5 ^ 0)) 82.5327464943 0.7071154319 3.8538536054 0.2595959279 9.7609673428 6.9146798407
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 7 9 9 0 0 _ a t 15.9375991 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 13 3 0 0 0 6 _ rfl (by norm_num))
    (log_upper_q 4 0 0 0 0 1 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_101 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.9507999 ≤ t ∧ t ≤ 15.9645418) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.9507999 15.9645418 2.6513233934 1.1640465403 45.7719383102 4.2722621495 3.7646755945 2.0003512477 4.2706535765 3.7628500409 5.0074973426 5.0061250214 2.1481755402
    ((2:ℝ) ^ 25 * 3 ^ 9 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 7)) 83.0801962509 0.7071153183 3.855636071 0.2594805363 9.7648334897 6.9175428946
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 25 9 0 0 0 7 _ a t 15.9507999 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 2 0 5 _ rfl (by norm_num))
    (log_upper_q 0 8 0 11 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_102 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.9645418 ≤ t ∧ t ≤ 15.9787887) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.9645418 15.9787887 2.6523286955 1.1655384522 45.8670808899 4.2739291962 3.7665673008 2.0012200615 4.2722621491 3.7646755943 5.0089196975 5.007497342 2.149023186
    ((2:ℝ) ^ 0 * 3 ^ 7 * 5 ^ 6 / (2 ^ 2 * 3 ^ 0 * 5 ^ 0)) 83.5172912979 0.7071152291 3.8574831707 0.2593605781 9.7688412281 6.9205220467
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 7 6 2 0 0 _ a t 15.9645418 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 11 0 2 0 5 _ rfl (by norm_num))
    (log_upper_q 0 8 0 11 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_103 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.9787887 ≤ t ∧ t ≤ 15.9936903) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.9787887 15.9936903 2.6533779813 1.1670952268 45.96659392 4.2756721546 3.7685449223 2.0021203866 4.2739291958 3.7665673006 5.010406983 5.0089196969 2.1499015549
    ((2:ℝ) ^ 26 * 3 ^ 4 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 4)) 84.2683573177 0.7071150792 3.8594142058 0.259236387 9.7730304095 6.923609326
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 26 4 0 0 0 4 _ a t 15.9787887 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 22 0 0 0 10 1 _ rfl (by norm_num))
    (log_upper_q 0 0 5 2 5 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_104 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.9936903 ≤ t ∧ t ≤ 16.0091662) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 15.9936903 16.0091662 2.6544670994 1.1687097392 46.0699754624 4.277481534 3.7705976624 2.003061632 4.2756721543 3.7685449221 5.0119511206 5.0104069825 2.1508198241
    ((2:ℝ) ^ 22 * 3 ^ 8 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 5)) 84.7934111763 0.7071149768 3.8614186398 0.2591066796 9.7773802826 6.9268370054
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 22 8 0 0 0 5 _ a t 15.9936903 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 7 0 0 0 2 0 _ rfl (by norm_num))
    (log_upper_q 0 3 6 17 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_105 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.0091662 ≤ t ∧ t ≤ 16.0253149) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.0091662 16.0253149 2.6556022937 1.1703920036 46.1778842001 4.2793687588 3.7727384526 2.0040386629 4.2774815337 3.7705976622 5.0135618811 5.0119511201 2.1517729812
    ((2:ℝ) ^ 12 * 3 ^ 7 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 85.5217536221 0.7071148378 3.863509106 0.2589721793 9.7819176854 6.9301874866
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 12 7 0 0 0 0 _ a t 16.0091662 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 6 1 8 0 0 _ rfl (by norm_num))
    (log_upper_q 6 9 0 0 0 8 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_106 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.0253149 ≤ t ∧ t ≤ 16.0421543) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.0253149 16.0421543 2.6567849786 1.1721436877 46.2904474014 4.2813358165 3.774969514 2.0050576382 4.2793687585 3.7727384524 5.0152409848 5.0135618805 2.152767032
    ((2:ℝ) ^ 2 * 3 ^ 6 * 5 ^ 5 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 86.2563519588 0.7071147011 3.8656877799 0.2588320547 9.7866478359 6.9336819006
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 2 6 5 0 0 0 _ a t 16.0253149 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 6 1 8 0 0 _ rfl (by norm_num))
    (log_upper_q 30 0 0 0 12 4 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_107 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.0421543 ≤ t ∧ t ≤ 16.0596868) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.0421543 16.0596868 2.6580152633 1.1739630473 46.4076621224 4.2833828774 3.7772910044 2.0061196196 4.2813358162 3.7749695138 5.0169886023 5.0152409842 2.1538030089
    ((2:ℝ) ^ 7 * 3 ^ 0 * 5 ^ 9 / (2 ^ 0 * 3 ^ 3 * 5 ^ 0)) 86.9481839019 0.7071145756 3.8679548229 0.2586861788 9.7915713317 6.9373239004
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 7 0 9 0 3 0 _ a t 16.0421543 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 1 0 6 0 7 0 _ rfl (by norm_num))
    (log_upper_q 15 0 0 0 4 3 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_108 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.0596868 ≤ t ∧ t ≤ 16.0779062) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.0596868 16.0779062 2.6592903298 1.1758507023 46.5295016693 4.2855091032 3.7797019369 2.007224687 4.283382877 3.7772910041 5.0188040444 5.0169886017 2.1548809865
    ((2:ℝ) ^ 26 * 3 ^ 7 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 6)) 87.5743219326 0.7071144645 3.8703092786 0.2585345605 9.796683496 6.9411137722
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 26 7 0 0 0 6 _ a t 16.0596868 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 1 0 6 0 7 0 _ rfl (by norm_num))
    (log_upper_q 0 4 0 0 0 2 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_109 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.0779062 ≤ t ∧ t ≤ 16.0969586) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.0779062 16.0969586 2.6606230518 1.1778215355 46.6569668433 4.2877314135 3.7822214546 2.0083723756 4.2855091029 3.7797019367 5.0207017872 5.0188040438 2.156000508
    ((2:ℝ) ^ 10 * 3 ^ 1 * 5 ^ 5 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 88.5336112848 0.7071142989 3.8727698501 0.2583772841 9.8020285759 6.945049935
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 10 1 5 0 0 0 _ a t 16.0779062 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 1 7 14 0 0 _ rfl (by norm_num))
    (log_upper_q 0 12 0 15 0 1 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_110 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.0969586 ≤ t ∧ t ≤ 16.1168245) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.0969586 16.1168245 2.6620108475 1.1798712202 46.7899001866 4.290047386 3.7848467646 2.0095718039 4.2877314131 3.7822214544 5.0226797963 5.0207017866 2.1571704641
    ((2:ℝ) ^ 23 * 3 ^ 6 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 4)) 89.3802068916 0.7071141572 3.8753338194 0.2582131237 9.8075995967 6.9491636762
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 23 6 0 0 0 4 _ a t 16.0969586 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 9 8 29 0 0 _ rfl (by norm_num))
    (log_upper_q 0 0 4 6 1 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_111 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.1168245 ≤ t ∧ t ≤ 16.1374967) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.1168245 16.1374967 2.6634532571 1.1820001668 46.9282842658 4.2924560305 3.7875766965 2.0108216485 4.2900473856 3.7848467644 5.0247372604 5.0226797957 2.1583895596
    ((2:ℝ) ^ 13 * 3 ^ 5 * 5 ^ 1 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 90.1479463577 0.7071140321 3.8780000531 0.2580422866 9.8133945861 6.9534504744
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 13 5 1 0 0 0 _ a t 16.1168245 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 9 7 0 0 0 7 _ rfl (by norm_num))
    (log_upper_q 17 5 0 0 0 10 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_112 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.1374967 ≤ t ∧ t ≤ 16.1591107) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.1374967 16.1591107 2.6649590135 1.1842215654 47.073026359 4.2949729655 3.7904288981 2.0121213589 4.2924560302 3.7875766963 5.0268875595 5.0247372598 2.1596572529
    ((2:ℝ) ^ 20 * 3 ^ 5 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 2)) 91.2233297249 0.7071138622 3.8807857982 0.2578648753 9.8194506316 6.9579084572
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 20 5 0 0 0 2 _ a t 16.1374967 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 18 0 0 0 6 2 _ rfl (by norm_num))
    (log_upper_q 0 0 10 12 6 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_113 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.1591107 ≤ t ∧ t ≤ 16.1816665) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.1591107 16.1816665 2.6665271572 1.1865340542 47.2241184212 4.2975980005 3.7934030937 2.0134793444 4.2949729651 3.7904288979 5.0291305745 5.0268875589 2.1609817412
    ((2:ℝ) ^ 4 * 3 ^ 0 * 5 ^ 9 / (2 ^ 0 * 3 ^ 1 * 5 ^ 0)) 92.2225886248 0.7071137095 3.8836907977 0.2576797721 9.8257665404 6.962566488
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 4 0 9 0 1 0 _ a t 16.1591107 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 18 0 0 0 6 2 _ rfl (by norm_num))
    (log_upper_q 11 0 0 0 0 4 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_114 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.1816665 ≤ t ∧ t ≤ 16.2052073) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.1816665 16.2052073 2.6681616715 1.1889424428 47.3818796855 4.3003359606 3.7965046861 2.0148954819 4.2975980001 3.7934030935 5.0314704745 5.029130574 2.1623628989
    ((2:ℝ) ^ 26 * 3 ^ 0 * 5 ^ 5 / (2 ^ 0 * 3 ^ 9 * 5 ^ 0)) 93.2700754747 0.7071135548 3.8867203414 0.2574870278 9.8323556069 6.9674241653
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 26 0 5 0 9 0 _ a t 16.1816665 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 10 0 12 0 0 _ rfl (by norm_num))
    (log_upper_q 0 8 0 4 0 3 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_115 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.2052073 ≤ t ∧ t ≤ 16.2297476) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.2052073 16.2297476 2.669863226 1.1914460789 47.5463941242 4.303188315 3.7997352712 2.0163723528 4.3003359602 3.7965046859 5.0339085645 5.0314704739 2.1638032374
    ((2:ℝ) ^ 9 * 3 ^ 12 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 2)) 94.2682862875 0.7071134121 3.8898760021 0.2572863269 9.8392214627 6.9724903657
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 9 12 0 0 0 2 _ a t 16.2052073 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 12 0 4 0 11 0 _ rfl (by norm_num))
    (log_upper_q 5 0 2 0 5 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_116 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.2297476 ≤ t ∧ t ≤ 16.2553617) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.2297476 16.2553617 2.6716353429 1.1940530877 47.7181796066 4.3061634635 3.8031042888 2.0179107261 4.3031883146 3.799735271 5.0364520782 5.0339085639 2.1653035008
    ((2:ℝ) ^ 16 * 3 ^ 12 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 5)) 95.3928196185 0.7071132567 3.8931670157 0.2570776034 9.8463828695 6.9777677519
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 16 12 0 0 0 5 _ a t 16.2297476 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 0 5 3 3 0 _ rfl (by norm_num))
    (log_upper_q 0 11 4 25 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_117 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.2553617 ≤ t ∧ t ≤ 16.282161) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.2553617 16.282161 2.6734865355 1.1967735485 47.8979942029 4.3092740774 3.8066260036 2.0195151073 4.3061634631 3.8031042886 5.0391119094 5.0364520776 2.1668680759
    ((2:ℝ) ^ 17 * 3 ^ 7 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 2)) 96.7570602343 0.7071130754 3.8966073336 0.2568602878 9.8538719532 6.9832718048
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 17 7 0 0 0 2 _ a t 16.2553617 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 20 3 0 0 0 9 _ rfl (by norm_num))
    (log_upper_q 0 0 8 1 10 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_118 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.282161 ≤ t ∧ t ≤ 16.3101164) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.282161 16.3101164 2.6754139473 1.1996032913 48.0856462419 4.3125164897 3.8102961737 2.0211923008 4.309274077 3.8066260034 5.0418849883 5.0391119088 2.1685035908
    ((2:ℝ) ^ 24 * 3 ^ 7 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 5)) 97.9112812403 0.7071129279 3.9001928301 0.2566335057 9.861679518 6.9890258977
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 24 7 0 0 0 5 _ a t 16.282161 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 5 11 0 0 0 8 _ rfl (by norm_num))
    (log_upper_q 7 4 0 0 0 5 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_119 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.3101164 ≤ t ∧ t ≤ 16.3393611) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.3101164 16.3393611 2.6774261534 1.2025550929 48.2820445635 4.3159058347 3.814131832 2.022940299 4.3125164893 3.8102961735 5.0447843299 5.0418849878 2.1702080793
    ((2:ℝ) ^ 10 * 3 ^ 10 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 1)) 99.3675917784 0.707112749 3.903940165 0.2563975792 9.8698419915 6.9950231736
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 10 10 0 0 0 1 _ a t 16.3101164 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 29 0 0 0 10 4 _ rfl (by norm_num))
    (log_upper_q 16 0 0 0 9 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_120 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.3393611 ≤ t ∧ t ≤ 16.3699269) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.3393611 16.3699269 2.6795250374 1.205631058 48.4874166506 4.3194454475 3.8181366439 2.0247672276 4.3159058343 3.8141318318 5.0478128665 5.0447843294 2.1719894561
    ((2:ℝ) ^ 11 * 3 ^ 5 * 5 ^ 2 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 100.7886747472 0.7071125819 3.9078529414 0.256151467 9.8783678487 7.0012915451
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 11 5 2 0 0 0 _ a t 16.3393611 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 6 0 1 0 2 _ rfl (by norm_num))
    (log_upper_q 0 7 2 14 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_121 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.3699269 ≤ t ∧ t ≤ 16.4018827) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.3699269 16.4018827 2.6817157743 1.2088365926 48.7022403151 4.3231429278 3.8223190908 2.0266748473 4.3194454471 3.8181366437 5.0509771862 5.047812866 2.1738494284
    ((2:ℝ) ^ 0 * 3 ^ 8 * 5 ^ 6 / (2 ^ 3 * 3 ^ 0 * 5 ^ 0)) 102.2877815379 0.7071124131 3.9119394694 0.2558949928 9.8872768325 7.0078370914
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 8 6 3 0 0 _ a t 16.3699269 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 8 0 3 0 7 0 _ rfl (by norm_num))
    (log_upper_q 0 0 7 5 6 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_122 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.4018827 ≤ t ∧ t ≤ 16.4353661) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.4018827 16.4353661 2.6840038898 1.2121846002 48.9274422848 4.327013771 3.8266965691 2.0286672144 4.3231429274 3.8223190906 5.0542906461 5.0509771856 2.1757919404
    ((2:ℝ) ^ 15 * 3 ^ 4 * 5 ^ 1 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 104.0941490458 0.7071122194 3.9162167728 0.2556276773 9.8966024277 7.01467377
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 15 4 1 0 0 0 _ a t 16.4018827 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 1 4 7 0 0 _ rfl (by norm_num))
    (log_upper_q 3 8 0 0 0 6 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_123 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.4353661 ≤ t ∧ t ≤ 16.4704107) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.4353661 16.4704107 2.6863941559 1.215676624 49.1632797278 4.3310613912 3.8312727952 2.030752634 4.3270137706 3.8266965688 5.0577562748 5.0542906456 2.1778250778
    ((2:ℝ) ^ 10 * 3 ^ 0 * 5 ^ 10 / (2 ^ 0 * 3 ^ 6 * 5 ^ 0)) 105.8303383689 0.7071120424 3.9206885125 0.25534848 9.906357026 7.0218301246
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 10 0 10 0 6 0 _ a t 16.4353661 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 16 7 0 0 0 10 _ rfl (by norm_num))
    (log_upper_q 12 0 0 0 5 1 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_124 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.4704107 ≤ t ∧ t ≤ 16.5071257) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.4704107 16.5071257 2.6888922832 1.2193222025 49.410503788 4.3352978876 3.8360612914 2.0329328966 4.3310613908 3.831272795 5.0613845473 5.0577562743 2.1799505734
    ((2:ℝ) ^ 13 * 3 ^ 0 * 5 ^ 6 / (2 ^ 0 * 3 ^ 2 * 5 ^ 0)) 107.7600523372 0.7071118557 3.9253679333 0.2550572424 9.9165688256 7.029312349
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 13 0 6 0 2 0 _ a t 16.4704107 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 0 10 13 4 0 _ rfl (by norm_num))
    (log_upper_q 6 0 5 0 10 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_125 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.5071257 ≤ t ∧ t ≤ 16.545584) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.5071257 16.545584 2.6915024982 1.2231263754 49.6696197734 4.3397311062 3.8410707533 2.0352144665 4.3352978872 3.8360612912 5.0651823102 5.0613845467 2.1821747154
    ((2:ℝ) ^ 16 * 3 ^ 2 * 5 ^ 2 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 109.7249517467 0.7071116755 3.9302635677 0.2547531893 9.9272571433 7.03714268
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 16 2 2 0 0 0 _ a t 16.5071257 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 10 2 0 0 0 4 _ rfl (by norm_num))
    (log_upper_q 14 4 0 0 0 8 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_126 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.545584 ≤ t ∧ t ≤ 16.5858637) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.545584 16.5858637 2.6942287818 1.2270955944 49.9411828565 4.3443694334 3.84631047 2.0376015107 4.3397311058 3.8410707531 5.0691568861 5.0651823096 2.1845015509
    ((2:ℝ) ^ 19 * 3 ^ 6 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 2)) 111.7256781697 0.7071115018 3.9353845316 0.2544358624 9.9384419882 7.0453354781
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 19 6 0 0 0 2 _ a t 16.545584 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 19 0 1 0 11 0 _ rfl (by norm_num))
    (log_upper_q 23 0 0 0 9 3 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_127 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.5858637 ≤ t ∧ t ≤ 16.6281115) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.5858637 16.6281115 2.6970804441 1.2312422406 50.2262095894 4.3492290781 3.851798545 2.0400984818 4.3443694331 3.8463104698 5.0733223173 5.0691568855 2.1869354039
    ((2:ℝ) ^ 16 * 3 ^ 5 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 114.0295732344 0.707111313 3.9407485598 0.2541047748 9.9501632615 7.0539060881
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 16 5 0 0 0 0 _ a t 16.5858637 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 5 3 11 0 0 _ rfl (by norm_num))
    (log_upper_q 2 0 4 0 6 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_128 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.6281115 ≤ t ∧ t ≤ 16.6724684) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.6281115 16.6724684 2.7000657047 1.2355763349 50.5256560707 4.3543254901 3.8575521943 2.0427140358 4.3492290778 3.8517985448 5.0776920186 5.0733223168 2.1894846938
    ((2:ℝ) ^ 22 * 3 ^ 0 * 5 ^ 7 / (2 ^ 0 * 3 ^ 9 * 5 ^ 0)) 116.5879964009 0.7071111163 3.9463725257 0.2537588951 9.9624583914 7.0628842904
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 22 0 7 0 9 0 _ a t 16.6281115 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 0 8 2 8 0 _ rfl (by norm_num))
    (log_upper_q 10 8 0 0 0 9 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_129 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.6724684 ≤ t ∧ t ≤ 16.7190279) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.6724684 16.7190279 2.7031896551 1.2401061649 50.8402103836 4.3596685624 3.8635823314 2.04545641 4.3543254898 3.8575521941 5.0822746616 5.077692018 2.1921574296
    ((2:ℝ) ^ 27 * 3 ^ 4 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 4)) 119.1741530564 0.7071109302 3.9522671483 0.2533972639 9.9753517112 7.0722984382
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 27 4 0 0 0 4 _ a t 16.6724684 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 6 0 0 0 5 _ rfl (by norm_num))
    (log_upper_q 4 3 0 0 0 3 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_130 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.7190279 ≤ t ∧ t ≤ 16.7679346) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.7190279 16.7679346 2.7064607249 1.2448423776 51.1708752445 4.3652739518 3.8699063466 2.0483308419 4.359668562 3.8635823312 5.0870838833 5.082274661 2.1949586942
    ((2:ℝ) ^ 3 * 3 ^ 6 * 5 ^ 5 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 121.9855859237 0.7071107411 3.9584494833 0.2530193336 9.9888815765 7.0821665964
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 3 6 5 0 0 0 _ a t 16.7190279 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 15 0 0 0 7 0 _ rfl (by norm_num))
    (log_upper_q 0 0 3 2 2 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_131 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.7679346 ≤ t ∧ t ≤ 16.8193188) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.7679346 16.8193188 2.7098860596 1.2497945203 51.5185697374 4.3711555536 3.8765396079 2.0513456606 4.3652739514 3.8699063464 5.092131836 5.0870838827 2.1978965811
    ((2:ℝ) ^ 17 * 3 ^ 6 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 1)) 124.9132723923 0.7071105577 3.9649346163 0.2526241662 10.0030819586 7.0925174515
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 17 6 0 0 0 1 _ a t 16.7679346 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 9 2 15 0 0 _ rfl (by norm_num))
    (log_upper_q 0 0 9 8 7 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_132 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.8193188 ≤ t ∧ t ≤ 16.8733807) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.8193188 16.8733807 2.7134769469 1.2549788969 51.8846955578 4.3773351224 3.8835063064 2.0545082356 4.3711555533 3.8765396077 5.0974374479 5.0921318355 2.2009782466
    ((2:ℝ) ^ 10 * 3 ^ 9 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 128.2834424397 0.7071103619 3.9717462673 0.2522109686 10.0180054756 7.1033764084
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 10 9 0 0 0 0 _ a t 16.8193188 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 4 8 21 0 0 _ rfl (by norm_num))
    (log_upper_q 9 0 1 0 6 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_133 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.8733807 ≤ t ∧ t ≤ 16.9302665) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.8733807 16.9302665 2.7172421149 1.2604040753 52.2702716101 4.383828073 3.8908234388 2.0578301494 4.3773351221 3.8835063062 5.1030142402 5.0974374474 2.2042149484
    ((2:ℝ) ^ 3 * 3 ^ 12 * 5 ^ 1 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 131.7445380518 0.7071101762 3.9789011312 0.2517784201 10.0336910996 7.1147833487
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 3 12 1 0 0 0 _ a t 16.8733807 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 26 0 0 0 11 2 _ rfl (by norm_num))
    (log_upper_q 3 0 7 0 11 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_134 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.9302665 ≤ t ∧ t ≤ 16.9901863) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.9302665 16.9901863 2.721192185 1.2660880961 52.6768011553 4.3906569411 3.8985159781 2.0613195604 4.3838280727 3.8908234386 5.108881887 5.1030142396 2.2076146047
    ((2:ℝ) ^ 0 * 3 ^ 10 * 5 ^ 8 / (2 ^ 10 * 3 ^ 0 * 5 ^ 0)) 135.6161855821 0.7071099851 3.986423712 0.2513256719 10.0501924626 7.1267664126
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 10 8 10 0 0 _ a t 16.9302665 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 5 0 4 0 0 _ rfl (by norm_num))
    (log_upper_q 0 11 0 4 0 5 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_135 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 16.9901863 ≤ t ∧ t ≤ 17.0533247) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 16.9901863 17.0533247 2.7253376116 1.2720421109 53.1055749255 4.3978411493 3.9066053335 2.0649884379 4.3906569407 3.8985159779 5.1150574323 5.1088818865 2.2111888431
    ((2:ℝ) ^ 15 * 3 ^ 6 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 139.6574333552 0.7071098024 3.99433504 0.2508514078 10.0675580359 7.1393668416
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 15 6 0 0 0 0 _ a t 16.9901863 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 0 6 10 0 0 _ rfl (by norm_num))
    (log_upper_q 0 0 6 1 7 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_136 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 17.0533247 ≤ t ∧ t ≤ 17.1198852) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 17.0533247 17.1198852 2.7296898808 1.2782811599 53.5580617273 4.4054020559 3.9151150343 2.0688470597 4.3978411489 3.9066053333 5.1215596292 5.1150574317 2.2149476391
    ((2:ℝ) ^ 25 * 3 ^ 10 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 7)) 143.9002792235 0.7071096269 4.0026582307 0.2503545622 10.0858411892 7.1526200863
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 25 10 0 0 0 7 _ a t 17.0533247 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 22 0 0 0 7 3 _ rfl (by norm_num))
    (log_upper_q 16 0 0 0 6 2 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_137 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 17.1198852 ≤ t ∧ t ≤ 17.1901921) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 17.1198852 17.1901921 2.7342662902 1.2848277476 54.036503123 4.4133744656 3.9240836678 2.0729067235 4.4054020555 3.9151150341 5.1284188534 5.1215596287 2.2189019576
    ((2:ℝ) ^ 8 * 3 ^ 12 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 1)) 149.0520865301 0.7071094336 4.0114311426 0.249833971 10.1051257938 7.1665651186
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 8 12 0 0 0 1 _ a t 17.1198852 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 16 0 3 0 12 0 _ rfl (by norm_num))
    (log_upper_q 10 0 4 0 11 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_138 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 17.1901921 ≤ t ∧ t ≤ 17.2644673) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 17.1901921 17.2644673 2.7390777658 1.291698834 54.5425358666 4.4217812445 3.933536301 2.0771859219 4.4133744653 3.9240836676 5.1356552781 5.1284188528 2.2230697661
    ((2:ℝ) ^ 6 * 3 ^ 6 * 5 ^ 4 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 154.3012413334 0.7071092562 4.0206784268 0.2492875896 10.1254679363 7.1812656475
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 6 6 4 0 0 0 _ a t 17.1901921 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 12 6 29 0 0 _ rfl (by norm_num))
    (log_upper_q 12 0 0 0 2 3 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_139 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 17.2644673 ≤ t ∧ t ≤ 17.3430355) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 17.2644673 17.3430355 2.7441426981 1.2989158511 55.0784544911 4.4306565624 3.9435106227 2.0816967092 4.4217812441 3.9335363008 5.1432988768 5.1356552776 2.2274627554
    ((2:ℝ) ^ 21 * 3 ^ 1 * 5 ^ 1 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 160.2641391536 0.7071090754 4.0304370994 0.2487142452 10.1469528067 7.1967632933
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 21 1 1 0 0 0 _ a t 17.2644673 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 3 5 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 0 9 5 24 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_140 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 17.3430355 ≤ t ∧ t ≤ 17.4262065) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 17.3430355 17.4262065 2.7494767667 1.306499668 55.6464885468 4.440032497 3.9540418601 2.0864571762 4.4306565621 3.9435106225 5.1513779065 5.1432988762 2.2320984891
    ((2:ℝ) ^ 6 * 3 ^ 12 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 166.6454238507 0.7071089031 4.0407417898 0.2481120473 10.1696592235 7.2131204412
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 6 12 0 0 0 0 _ a t 17.3430355 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 8 4 18 0 0 _ rfl (by norm_num))
    (log_upper_q 0 10 0 7 0 3 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_141 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 17.4262065 ≤ t ∧ t ≤ 17.514336) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 17.4262065 17.514336 2.7550977536 1.3144729607 56.2491778247 4.4499458507 3.9651704291 2.0914842548 4.4400324966 3.9540418599 5.1599247897 5.1513779059 2.2369933951
    ((2:ℝ) ^ 0 * 3 ^ 10 * 5 ^ 4 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 173.5890240163 0.7071087367 4.0516322281 0.2474793125 10.1936773668 7.2303955286
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 10 4 0 0 0 _ a t 17.4262065 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 14 1 0 0 0 5 _ rfl (by norm_num))
    (log_upper_q 0 0 8 4 8 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_142 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 17.514336 ≤ t ∧ t ≤ 17.6078411) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 17.514336 17.6078411 2.7610272857 1.3228637207 56.8895249547 4.460439796 3.9769437551 2.0967973715 4.4499458503 3.9651704289 5.1689775523 5.1599247892 2.2421663227
    ((2:ℝ) ^ 11 * 3 ^ 9 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 181.4206434643 0.7071085716 4.0631550317 0.2468141095 10.219113935 7.2486555994
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 11 9 0 0 0 0 _ a t 17.514336 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 4 2 7 0 0 _ rfl (by norm_num))
    (log_upper_q 0 9 2 17 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_143 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 17.6078411 ≤ t ∧ t ≤ 17.7071722) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 17.6078411 17.7071722 2.7672880201 1.3317009601 57.5707781342 4.4715606083 3.9894125798 2.1024193203 4.4604397957 3.9769437549 5.1785770281 5.1689775517 2.2476393907
    ((2:ℝ) ^ 1 * 3 ^ 11 * 5 ^ 3 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 190.1573360248 0.7071084108 4.075360096 0.2461141631 10.2460831611 7.2679793133
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 1 11 3 0 0 0 _ a t 17.6078411 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 7 9 28 0 0 _ rfl (by norm_num))
    (log_upper_q 24 0 0 0 11 2 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_144 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 17.7071722 ≤ t ∧ t ≤ 17.8128246) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 17.7071722 17.8128246 2.7739044487 1.3410156324 58.2965181406 4.4833588607 4.0026322753 2.108374503 4.471560608 3.9894125796 5.1887679111 5.1785770275 2.2534362737
    ((2:ℝ) ^ 23 * 3 ^ 6 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 3)) 199.861886278 0.7071082564 4.0883018861 0.2453770898 10.2747100201 7.2884509053
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 23 6 0 0 0 3 _ a t 17.7071722 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 8 1 11 0 0 _ rfl (by norm_num))
    (log_upper_q 11 6 0 0 0 8 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_145 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 17.8128246 ≤ t ∧ t ≤ 17.9253583) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 17.8128246 17.9253583 2.7809041508 1.3508425524 59.0708088443 4.4958914994 4.0166651381 2.1146895617 4.4833588604 4.0026322751 5.1996005746 5.1887679106 2.2595828151
    ((2:ℝ) ^ 9 * 3 ^ 12 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 1)) 210.7918776059 0.7071081074 4.1020416882 0.2446003324 10.3051355681 7.3101623648
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 9 12 0 0 0 1 _ a t 17.8128246 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 6 9 0 0 0 7 _ rfl (by norm_num))
    (log_upper_q 0 4 5 16 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_146 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 17.9253583 ≤ t ∧ t ≤ 18.0453867) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 17.9253583 18.0453867 2.7883161336 1.3612184438 59.8981114738 4.5092204176 4.0315787518 2.1213944785 4.495891499 4.0166651379 5.2111298713 5.1996005741 2.2661080973
    ((2:ℝ) ^ 27 * 3 ^ 11 * 5 ^ 0 / (2 ^ 0 * 3 ^ 0 * 5 ^ 8)) 222.9298773131 0.7071079669 4.1166460149 0.2437810428 10.3375126071 7.3332172271
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 27 11 0 0 0 8 _ a t 17.9253583 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 9 0 4 0 9 0 _ rfl (by norm_num))
    (log_upper_q 10 0 2 0 8 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_147 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 18.0453867 ≤ t ∧ t ≤ 18.1735856) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 18.0453867 18.1735856 2.7961725695 1.3721832185 60.7833784974 4.5234132769 4.0474468658 2.1285218 4.5092204172 4.0315787516 5.2234158781 5.2111298708 2.2730436841
    ((2:ℝ) ^ 1 * 3 ^ 7 * 5 ^ 6 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 236.225041502 0.7071078372 4.132187473 0.2429161984 10.3720095642 7.3577279169
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 1 7 6 0 0 0 _ a t 18.0453867 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 11 0 0 0 0 3 _ rfl (by norm_num))
    (log_upper_q 21 0 0 0 12 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_148 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 18.1735856 ≤ t ∧ t ≤ 18.3107969) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 18.1735856 18.3107969 2.8045136151 1.3837877799 61.7327643104 4.538554723 4.0643618726 2.1361070632 4.5234132766 4.0474468656 5.2365336565 5.2234158776 2.2804240346
    ((2:ℝ) ^ 18 * 3 ^ 0 * 5 ^ 9 / (2 ^ 0 * 3 ^ 8 * 5 ^ 0)) 252.4216340262 0.707107706 4.148756996 0.2420025729 10.4088363399 7.3838172241
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 18 0 9 0 8 0 _ a t 18.1735856 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 13 9 0 0 0 10 _ rfl (by norm_num))
    (log_upper_q 17 0 0 0 8 1 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_149 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 18.3107969 ≤ t ∧ t ≤ 18.4578944) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 18.3107969 18.4578944 2.8133788134 1.396078983 62.7526636338 4.5547312186 4.0824177801 2.14419477 4.5385547227 4.0643618724 5.250560183 5.2365336559 2.2882923122
    ((2:ℝ) ^ 13 * 3 ^ 7 * 5 ^ 1 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 270.4463041455 0.7071075869 4.166447181 0.2410360504 10.4482075996 7.4116388673
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 13 7 1 0 0 0 _ a t 18.3107969 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 1 0 2 0 1 0 _ rfl (by norm_num))
    (log_upper_q 28 0 0 0 12 3 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_150 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 18.4578944 ≤ t ∧ t ≤ 18.6158808) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 18.4578944 18.6158808 2.8228150368 1.4091147892 63.8505388484 4.572041434 4.1017217521 2.1528302582 4.5547312183 4.0824177799 5.2655834089 5.2505601825 2.2966924737
    ((2:ℝ) ^ 11 * 3 ^ 4 * 5 ^ 4 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 290.9539428612 0.7071074773 4.1853636057 0.2400126431 10.4903713384 7.441349555
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 11 4 4 0 0 0 _ a t 18.4578944 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 3 8 0 0 0 5 _ rfl (by norm_num))
    (log_upper_q 24 0 0 0 8 4 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_151 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 18.6158808 ≤ t ∧ t ≤ 18.7859241) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 18.6158808 18.7859241 2.8328701237 1.4229582747 65.0349992049 4.5905997619 4.1223979225 2.1620652302 4.5720414336 4.1017217519 5.2817054003 5.2655834083 2.3056746452
    ((2:ℝ) ^ 5 * 3 ^ 5 * 5 ^ 6 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 314.9669277857 0.7071073752 4.205628587 0.2389278673 10.5356073293 7.4731280197
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 5 5 6 0 0 0 _ a t 18.6158808 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 14 4 0 0 0 7 _ rfl (by norm_num))
    (log_upper_q 5 4 0 0 0 4 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_152 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 18.7859241 ≤ t ∧ t ≤ 18.969346) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 18.7859241 18.969346 2.8436054415 1.4376791821 66.3159149399 4.6105344673 4.1445852062 2.1719595948 4.5905997616 4.1223979223 5.2990408411 5.2817053998 2.3152969103
    ((2:ℝ) ^ 10 * 3 ^ 2 * 5 ^ 6 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 342.8926045287 0.7071072824 4.2273790594 0.2377765843 10.5842410333 7.5071813818
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 10 2 6 0 0 0 _ a t 18.7859241 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 25 0 0 0 0 9 _ rfl (by norm_num))
    (log_upper_q 10 0 0 0 5 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_153 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 18.969346 ≤ t ∧ t ≤ 19.167673) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 18.969346 19.167673 2.8550850116 1.4533567835 67.7047018952 4.6319925598 4.1684425787 2.1825804394 4.6105344669 4.144585206 5.3177213951 5.2990408406 2.3256243063
    ((2:ℝ) ^ 0 * 3 ^ 11 * 5 ^ 6 / (2 ^ 4 * 3 ^ 0 * 5 ^ 0)) 375.8320791719 0.7071071984 4.2507717784 0.2365531896 10.6366388359 7.5437416445
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 0 11 6 4 0 0 _ a t 18.969346 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 0 6 5 17 0 0 _ rfl (by norm_num))
    (log_upper_q 0 7 0 9 0 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma lint_154 (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 19.167673 ≤ t ∧ t ≤ 19.1885) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) :=
  interval_low t a L2 L3 L5 eg 19.167673 19.1885 2.8562828773 1.4549880638 67.8507535214 4.634240183 4.1709400058 2.194004581 4.6319925595 4.1684425785 5.3196792982 5.3177213945 2.3367313009
    ((2:ℝ) ^ 2 * 3 ^ 3 * 5 ^ 9 / (2 ^ 0 * 3 ^ 0 * 5 ^ 0)) 415.0055142401 0.7071071234 4.2532208633 0.2352513972 10.6421300278 7.5830745084
    hL2 hL3 hL5 heg ht (by norm_num)
    (ca_le 2 3 9 0 0 0 _ a t 19.167673 rfl ha hat ht.1 (by norm_num)) (by positivity)
    (log_upper_q 21 4 0 0 0 10 _ rfl (by norm_num))
    (log_upper_q 0 0 5 0 6 0 _ rfl (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

lemma all_low (t a L2 L3 L5 eg : ℝ)
    (hL2 : 0.6931471803 < L2 ∧ L2 < 0.6931471808) (hL3 : 1.0986122885 < L3 ∧ L3 < 1.0986122888)
    (hL5 : 1.6094379123 < L5 ∧ L5 < 1.6094379126) (heg : 0 ≤ eg ∧ eg ≤ 1.781081)
    (ha : 0 < a) (hat : t = log a) (ht : 15.60727 ≤ t) (ht2 : t ≤ 19.1885) :
    Klow t a L2 L3 L5 eg ≤ 0.24956 * (3 * t) ^ ((3 : ℝ) / 2) := by
  rcases le_or_gt t 15.6075928 with h0 | h0
  · exact lint_0 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨ht, h0⟩
  rcases le_or_gt t 15.6079446 with h1 | h1
  · exact lint_1 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h0.le, h1⟩
  rcases le_or_gt t 15.608302 with h2 | h2
  · exact lint_2 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h1.le, h2⟩
  rcases le_or_gt t 15.6086651 with h3 | h3
  · exact lint_3 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h2.le, h3⟩
  rcases le_or_gt t 15.6090579 with h4 | h4
  · exact lint_4 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h3.le, h4⟩
  rcases le_or_gt t 15.609457 with h5 | h5
  · exact lint_5 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h4.le, h5⟩
  rcases le_or_gt t 15.6098793 with h6 | h6
  · exact lint_6 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h5.le, h6⟩
  rcases le_or_gt t 15.6103083 with h7 | h7
  · exact lint_7 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h6.le, h7⟩
  rcases le_or_gt t 15.6107442 with h8 | h8
  · exact lint_8 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h7.le, h8⟩
  rcases le_or_gt t 15.611187 with h9 | h9
  · exact lint_9 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h8.le, h9⟩
  rcases le_or_gt t 15.6116368 with h10 | h10
  · exact lint_10 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h9.le, h10⟩
  rcases le_or_gt t 15.6120938 with h11 | h11
  · exact lint_11 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h10.le, h11⟩
  rcases le_or_gt t 15.6125581 with h12 | h12
  · exact lint_12 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h11.le, h12⟩
  rcases le_or_gt t 15.6130299 with h13 | h13
  · exact lint_13 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h12.le, h13⟩
  rcases le_or_gt t 15.6135093 with h14 | h14
  · exact lint_14 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h13.le, h14⟩
  rcases le_or_gt t 15.6139964 with h15 | h15
  · exact lint_15 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h14.le, h15⟩
  rcases le_or_gt t 15.6145904 with h16 | h16
  · exact lint_16 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h15.le, h16⟩
  rcases le_or_gt t 15.615194 with h17 | h17
  · exact lint_17 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h16.le, h17⟩
  rcases le_or_gt t 15.6158311 with h18 | h18
  · exact lint_18 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h17.le, h18⟩
  rcases le_or_gt t 15.6164785 with h19 | h19
  · exact lint_19 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h18.le, h19⟩
  rcases le_or_gt t 15.6171363 with h20 | h20
  · exact lint_20 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h19.le, h20⟩
  rcases le_or_gt t 15.6178047 with h21 | h21
  · exact lint_21 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h20.le, h21⟩
  rcases le_or_gt t 15.6184838 with h22 | h22
  · exact lint_22 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h21.le, h22⟩
  rcases le_or_gt t 15.6191738 with h23 | h23
  · exact lint_23 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h22.le, h23⟩
  rcases le_or_gt t 15.6199499 with h24 | h24
  · exact lint_24 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h23.le, h24⟩
  rcases le_or_gt t 15.6207623 with h25 | h25
  · exact lint_25 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h24.le, h25⟩
  rcases le_or_gt t 15.6215877 with h26 | h26
  · exact lint_26 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h25.le, h26⟩
  rcases le_or_gt t 15.6224264 with h27 | h27
  · exact lint_27 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h26.le, h27⟩
  rcases le_or_gt t 15.6233193 with h28 | h28
  · exact lint_28 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h27.le, h28⟩
  rcases le_or_gt t 15.624261 with h29 | h29
  · exact lint_29 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h28.le, h29⟩
  rcases le_or_gt t 15.6252181 with h30 | h30
  · exact lint_30 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h29.le, h30⟩
  rcases le_or_gt t 15.6261908 with h31 | h31
  · exact lint_31 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h30.le, h31⟩
  rcases le_or_gt t 15.6271794 with h32 | h32
  · exact lint_32 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h31.le, h32⟩
  rcases le_or_gt t 15.6282484 with h33 | h33
  · exact lint_33 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h32.le, h33⟩
  rcases le_or_gt t 15.6293348 with h34 | h34
  · exact lint_34 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h33.le, h34⟩
  rcases le_or_gt t 15.6304389 with h35 | h35
  · exact lint_35 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h34.le, h35⟩
  rcases le_or_gt t 15.6316356 with h36 | h36
  · exact lint_36 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h35.le, h36⟩
  rcases le_or_gt t 15.6328755 with h37 | h37
  · exact lint_37 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h36.le, h37⟩
  rcases le_or_gt t 15.6341594 with h38 | h38
  · exact lint_38 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h37.le, h38⟩
  rcases le_or_gt t 15.6354645 with h39 | h39
  · exact lint_39 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h38.le, h39⟩
  rcases le_or_gt t 15.636842 with h40 | h40
  · exact lint_40 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h39.le, h40⟩
  rcases le_or_gt t 15.6382894 with h41 | h41
  · exact lint_41 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h40.le, h41⟩
  rcases le_or_gt t 15.6397606 with h42 | h42
  · exact lint_42 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h41.le, h42⟩
  rcases le_or_gt t 15.6412963 with h43 | h43
  · exact lint_43 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h42.le, h43⟩
  rcases le_or_gt t 15.6428575 with h44 | h44
  · exact lint_44 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h43.le, h44⟩
  rcases le_or_gt t 15.6445188 with h45 | h45
  · exact lint_45 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h44.le, h45⟩
  rcases le_or_gt t 15.6462312 with h46 | h46
  · exact lint_46 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h45.le, h46⟩
  rcases le_or_gt t 15.647972 with h47 | h47
  · exact lint_47 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h46.le, h47⟩
  rcases le_or_gt t 15.6498159 with h48 | h48
  · exact lint_48 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h47.le, h48⟩
  rcases le_or_gt t 15.6517375 with h49 | h49
  · exact lint_49 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h48.le, h49⟩
  rcases le_or_gt t 15.653708 with h50 | h50
  · exact lint_50 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h49.le, h50⟩
  rcases le_or_gt t 15.655712 with h51 | h51
  · exact lint_51 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h50.le, h51⟩
  rcases le_or_gt t 15.6578473 with h52 | h52
  · exact lint_52 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h51.le, h52⟩
  rcases le_or_gt t 15.6600422 with h53 | h53
  · exact lint_53 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h52.le, h53⟩
  rcases le_or_gt t 15.662348 with h54 | h54
  · exact lint_54 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h53.le, h54⟩
  rcases le_or_gt t 15.6647395 with h55 | h55
  · exact lint_55 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h54.le, h55⟩
  rcases le_or_gt t 15.6671884 with h56 | h56
  · exact lint_56 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h55.le, h56⟩
  rcases le_or_gt t 15.6697759 with h57 | h57
  · exact lint_57 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h56.le, h57⟩
  rcases le_or_gt t 15.6724078 with h58 | h58
  · exact lint_58 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h57.le, h58⟩
  rcases le_or_gt t 15.6751814 with h59 | h59
  · exact lint_59 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h58.le, h59⟩
  rcases le_or_gt t 15.6780263 with h60 | h60
  · exact lint_60 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h59.le, h60⟩
  rcases le_or_gt t 15.6809205 with h61 | h61
  · exact lint_61 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h60.le, h61⟩
  rcases le_or_gt t 15.6840005 with h62 | h62
  · exact lint_62 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h61.le, h62⟩
  rcases le_or_gt t 15.6872072 with h63 | h63
  · exact lint_63 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h62.le, h63⟩
  rcases le_or_gt t 15.6905326 with h64 | h64
  · exact lint_64 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h63.le, h64⟩
  rcases le_or_gt t 15.6939725 with h65 | h65
  · exact lint_65 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h64.le, h65⟩
  rcases le_or_gt t 15.697512 with h66 | h66
  · exact lint_66 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h65.le, h66⟩
  rcases le_or_gt t 15.7012317 with h67 | h67
  · exact lint_67 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h66.le, h67⟩
  rcases le_or_gt t 15.7050886 with h68 | h68
  · exact lint_68 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h67.le, h68⟩
  rcases le_or_gt t 15.7090773 with h69 | h69
  · exact lint_69 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h68.le, h69⟩
  rcases le_or_gt t 15.7132564 with h70 | h70
  · exact lint_70 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h69.le, h70⟩
  rcases le_or_gt t 15.7175834 with h71 | h71
  · exact lint_71 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h70.le, h71⟩
  rcases le_or_gt t 15.722012 with h72 | h72
  · exact lint_72 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h71.le, h72⟩
  rcases le_or_gt t 15.7266542 with h73 | h73
  · exact lint_73 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h72.le, h73⟩
  rcases le_or_gt t 15.7314982 with h74 | h74
  · exact lint_74 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h73.le, h74⟩
  rcases le_or_gt t 15.7364474 with h75 | h75
  · exact lint_75 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h74.le, h75⟩
  rcases le_or_gt t 15.7416757 with h76 | h76
  · exact lint_76 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h75.le, h76⟩
  rcases le_or_gt t 15.7470947 with h77 | h77
  · exact lint_77 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h76.le, h77⟩
  rcases le_or_gt t 15.7526752 with h78 | h78
  · exact lint_78 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h77.le, h78⟩
  rcases le_or_gt t 15.7585228 with h79 | h79
  · exact lint_79 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h78.le, h79⟩
  rcases le_or_gt t 15.7645654 with h80 | h80
  · exact lint_80 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h79.le, h80⟩
  rcases le_or_gt t 15.770817 with h81 | h81
  · exact lint_81 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h80.le, h81⟩
  rcases le_or_gt t 15.7773192 with h82 | h82
  · exact lint_82 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h81.le, h82⟩
  rcases le_or_gt t 15.7841309 with h83 | h83
  · exact lint_83 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h82.le, h83⟩
  rcases le_or_gt t 15.7912046 with h84 | h84
  · exact lint_84 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h83.le, h84⟩
  rcases le_or_gt t 15.7985521 with h85 | h85
  · exact lint_85 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h84.le, h85⟩
  rcases le_or_gt t 15.8061732 with h86 | h86
  · exact lint_86 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h85.le, h86⟩
  rcases le_or_gt t 15.8141042 with h87 | h87
  · exact lint_87 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h86.le, h87⟩
  rcases le_or_gt t 15.8223451 with h88 | h88
  · exact lint_88 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h87.le, h88⟩
  rcases le_or_gt t 15.8309022 with h89 | h89
  · exact lint_89 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h88.le, h89⟩
  rcases le_or_gt t 15.8398136 with h90 | h90
  · exact lint_90 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h89.le, h90⟩
  rcases le_or_gt t 15.8490563 with h91 | h91
  · exact lint_91 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h90.le, h91⟩
  rcases le_or_gt t 15.8586169 with h92 | h92
  · exact lint_92 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h91.le, h92⟩
  rcases le_or_gt t 15.8686216 with h93 | h93
  · exact lint_93 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h92.le, h93⟩
  rcases le_or_gt t 15.8790058 with h94 | h94
  · exact lint_94 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h93.le, h94⟩
  rcases le_or_gt t 15.8898444 with h95 | h95
  · exact lint_95 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h94.le, h95⟩
  rcases le_or_gt t 15.9011071 with h96 | h96
  · exact lint_96 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h95.le, h96⟩
  rcases le_or_gt t 15.9127448 with h97 | h97
  · exact lint_97 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h96.le, h97⟩
  rcases le_or_gt t 15.9249114 with h98 | h98
  · exact lint_98 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h97.le, h98⟩
  rcases le_or_gt t 15.9375991 with h99 | h99
  · exact lint_99 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h98.le, h99⟩
  rcases le_or_gt t 15.9507999 with h100 | h100
  · exact lint_100 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h99.le, h100⟩
  rcases le_or_gt t 15.9645418 with h101 | h101
  · exact lint_101 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h100.le, h101⟩
  rcases le_or_gt t 15.9787887 with h102 | h102
  · exact lint_102 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h101.le, h102⟩
  rcases le_or_gt t 15.9936903 with h103 | h103
  · exact lint_103 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h102.le, h103⟩
  rcases le_or_gt t 16.0091662 with h104 | h104
  · exact lint_104 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h103.le, h104⟩
  rcases le_or_gt t 16.0253149 with h105 | h105
  · exact lint_105 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h104.le, h105⟩
  rcases le_or_gt t 16.0421543 with h106 | h106
  · exact lint_106 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h105.le, h106⟩
  rcases le_or_gt t 16.0596868 with h107 | h107
  · exact lint_107 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h106.le, h107⟩
  rcases le_or_gt t 16.0779062 with h108 | h108
  · exact lint_108 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h107.le, h108⟩
  rcases le_or_gt t 16.0969586 with h109 | h109
  · exact lint_109 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h108.le, h109⟩
  rcases le_or_gt t 16.1168245 with h110 | h110
  · exact lint_110 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h109.le, h110⟩
  rcases le_or_gt t 16.1374967 with h111 | h111
  · exact lint_111 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h110.le, h111⟩
  rcases le_or_gt t 16.1591107 with h112 | h112
  · exact lint_112 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h111.le, h112⟩
  rcases le_or_gt t 16.1816665 with h113 | h113
  · exact lint_113 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h112.le, h113⟩
  rcases le_or_gt t 16.2052073 with h114 | h114
  · exact lint_114 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h113.le, h114⟩
  rcases le_or_gt t 16.2297476 with h115 | h115
  · exact lint_115 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h114.le, h115⟩
  rcases le_or_gt t 16.2553617 with h116 | h116
  · exact lint_116 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h115.le, h116⟩
  rcases le_or_gt t 16.282161 with h117 | h117
  · exact lint_117 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h116.le, h117⟩
  rcases le_or_gt t 16.3101164 with h118 | h118
  · exact lint_118 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h117.le, h118⟩
  rcases le_or_gt t 16.3393611 with h119 | h119
  · exact lint_119 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h118.le, h119⟩
  rcases le_or_gt t 16.3699269 with h120 | h120
  · exact lint_120 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h119.le, h120⟩
  rcases le_or_gt t 16.4018827 with h121 | h121
  · exact lint_121 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h120.le, h121⟩
  rcases le_or_gt t 16.4353661 with h122 | h122
  · exact lint_122 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h121.le, h122⟩
  rcases le_or_gt t 16.4704107 with h123 | h123
  · exact lint_123 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h122.le, h123⟩
  rcases le_or_gt t 16.5071257 with h124 | h124
  · exact lint_124 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h123.le, h124⟩
  rcases le_or_gt t 16.545584 with h125 | h125
  · exact lint_125 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h124.le, h125⟩
  rcases le_or_gt t 16.5858637 with h126 | h126
  · exact lint_126 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h125.le, h126⟩
  rcases le_or_gt t 16.6281115 with h127 | h127
  · exact lint_127 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h126.le, h127⟩
  rcases le_or_gt t 16.6724684 with h128 | h128
  · exact lint_128 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h127.le, h128⟩
  rcases le_or_gt t 16.7190279 with h129 | h129
  · exact lint_129 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h128.le, h129⟩
  rcases le_or_gt t 16.7679346 with h130 | h130
  · exact lint_130 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h129.le, h130⟩
  rcases le_or_gt t 16.8193188 with h131 | h131
  · exact lint_131 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h130.le, h131⟩
  rcases le_or_gt t 16.8733807 with h132 | h132
  · exact lint_132 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h131.le, h132⟩
  rcases le_or_gt t 16.9302665 with h133 | h133
  · exact lint_133 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h132.le, h133⟩
  rcases le_or_gt t 16.9901863 with h134 | h134
  · exact lint_134 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h133.le, h134⟩
  rcases le_or_gt t 17.0533247 with h135 | h135
  · exact lint_135 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h134.le, h135⟩
  rcases le_or_gt t 17.1198852 with h136 | h136
  · exact lint_136 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h135.le, h136⟩
  rcases le_or_gt t 17.1901921 with h137 | h137
  · exact lint_137 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h136.le, h137⟩
  rcases le_or_gt t 17.2644673 with h138 | h138
  · exact lint_138 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h137.le, h138⟩
  rcases le_or_gt t 17.3430355 with h139 | h139
  · exact lint_139 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h138.le, h139⟩
  rcases le_or_gt t 17.4262065 with h140 | h140
  · exact lint_140 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h139.le, h140⟩
  rcases le_or_gt t 17.514336 with h141 | h141
  · exact lint_141 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h140.le, h141⟩
  rcases le_or_gt t 17.6078411 with h142 | h142
  · exact lint_142 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h141.le, h142⟩
  rcases le_or_gt t 17.7071722 with h143 | h143
  · exact lint_143 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h142.le, h143⟩
  rcases le_or_gt t 17.8128246 with h144 | h144
  · exact lint_144 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h143.le, h144⟩
  rcases le_or_gt t 17.9253583 with h145 | h145
  · exact lint_145 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h144.le, h145⟩
  rcases le_or_gt t 18.0453867 with h146 | h146
  · exact lint_146 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h145.le, h146⟩
  rcases le_or_gt t 18.1735856 with h147 | h147
  · exact lint_147 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h146.le, h147⟩
  rcases le_or_gt t 18.3107969 with h148 | h148
  · exact lint_148 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h147.le, h148⟩
  rcases le_or_gt t 18.4578944 with h149 | h149
  · exact lint_149 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h148.le, h149⟩
  rcases le_or_gt t 18.6158808 with h150 | h150
  · exact lint_150 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h149.le, h150⟩
  rcases le_or_gt t 18.7859241 with h151 | h151
  · exact lint_151 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h150.le, h151⟩
  rcases le_or_gt t 18.969346 with h152 | h152
  · exact lint_152 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h151.le, h152⟩
  rcases le_or_gt t 19.167673 with h153 | h153
  · exact lint_153 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h152.le, h153⟩
  exact lint_154 t a L2 L3 L5 eg hL2 hL3 hL5 heg ha hat ⟨h153.le, ht2⟩

lemma exp_gamma_le : rexp eulerMascheroniConstant ≤ 1.781081 := by
  have h1 : rexp eulerMascheroniConstant ≤ rexp 0.57722 :=
    Real.exp_le_exp.2 LL_JSConstants.euler_lt_057722.le
  have h2 := Real.exp_bound' (x := 0.57722) (by norm_num) (by norm_num) (n := 10) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

end CBL

open CBL in
theorem solution (x : ℝ) (hx : 2.16e20 ≤ x) :
    LL_Decomp119LeavesIIS124CaseBRatio.caseBDisplay x ≤
      0.24956 * x ^ ((5 : ℝ) / 6) * Real.log x ^ ((3 : ℝ) / 2) := by
  rcases le_or_gt 1e25 x with hbig | hsmall
  · exact LL_Decomp119LeavesIIS124CaseBRatio.caseB_ratio_high x hbig
  open LL_Decomp119LeavesIIS124CaseBRatio in
  have hx0 : 0 < x := by linarith
  unfold caseBDisplay U V frakF
  simp only []
  have ha : 0 < x ^ ((1:ℝ)/3) := Real.rpow_pos_of_pos hx0 _
  have ha3 : (x ^ ((1:ℝ)/3)) ^ 3 = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have h56 : x ^ ((5:ℝ)/6) = (x ^ ((1:ℝ)/3)) ^ 2 * √(x ^ ((1:ℝ)/3)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; norm_num
  rw [h56]
  generalize x ^ ((1:ℝ)/3) = a at ha ha3 ⊢
  subst ha3
  have ha6 : (6e6 : ℝ) ≤ a := le_of_pow_le_pow_left₀ (n := 3) (by norm_num) ha.le (by norm_num; linarith)
  have ht1 : (15.60727 : ℝ) ≤ log a := by
    have h1 : log (6e6 : ℝ) ≤ log a := Real.log_le_log (by norm_num) ha6
    rw [show (6e6 : ℝ) = 2 ^ 7 * 3 * 5 ^ 6 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h1
    have := Real.log_two_gt_d9; have := Real.log_three_gt_d9; have := Real.log_five_gt_d9
    push_cast at h1; linarith
  have ht2 : log a ≤ 19.1885 := by
    have h1 : log (a ^ 3) ≤ log (1e25 : ℝ) := Real.log_le_log (by positivity) hsmall.le
    rw [show (1e25 : ℝ) = 2 ^ 25 * 5 ^ 25 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow] at h1
    have := Real.log_two_lt_d9; have := Real.log_five_lt_d9
    push_cast at h1; linarith
  have hK := all_low (log a) a (log 2) (log 3) (log 5) (rexp eulerMascheroniConstant)
    ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩ ⟨Real.log_three_gt_d9, Real.log_three_lt_d9⟩
    ⟨Real.log_five_gt_d9, Real.log_five_lt_d9⟩ ⟨(Real.exp_pos _).le, exp_gamma_le⟩ ha rfl ht1 ht2
  have hR := reduce_low a ha6
  have hl3 : log (a ^ 3) = 3 * log a := by rw [Real.log_pow]; push_cast; ring
  rw [hl3]
  have hp : 0 ≤ a ^ 2 * √a := by positivity
  calc _ ≤ _ := hR
    _ ≤ a ^ 2 * √a * (0.24956 * (3 * log a) ^ ((3 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hK hp
    _ = _ := by ring
