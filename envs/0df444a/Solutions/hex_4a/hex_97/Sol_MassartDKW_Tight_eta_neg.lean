-- Prove2me | solution 1 for MassartDKW.Tight.eta_neg
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T19:33:25.384969+00:00
-- url     : https://prove2.me/submissions/aa456cb8-fafe-4533-97f2-dede3bf2ff24

import Mathlib
import Definitions.hex_78.hex_ee.Def_MassartDKW_Tight_Analytic
set_option autoImplicit false
namespace MassartDKW.Tight.EtaNeg

noncomputable def PP (l x : ℝ) : ℝ :=
  -l^3 + (l^4 + (1/4 + 3*0.4345) * l^2 + 3*0.4345/2) * x - 0.4345/2*(4*l^3 + l) * x^2
    + 0.4345/2*(4*l^4 + l^2) * x^3

lemma mono (l x X : ℝ) (hl : 0 < l) (hx : 0 ≤ x) (hxX : x ≤ X) (hX : 2 * l * X ≤ 1) :
    PP l x ≤ PP l X := by
  have h0 : 0 ≤ X := le_trans hx hxX
  have hb : 0 ≤ (l^4 + (1/4 + 3*0.4345) * l^2 + 3*0.4345/2) - 0.4345/2*(4*l^3 + l) * (X + x)
      + 0.4345/2*(4*l^4 + l^2) * (X^2 + X*x + x^2) := by
    have h1 : l * (X + x) ≤ 1 := by nlinarith
    have h2 : 0 ≤ 0.4345/2*(4*l^4 + l^2) * (X^2 + X*x + x^2) := by positivity
    nlinarith [mul_nonneg hl.le hl.le, mul_nonneg (mul_nonneg hl.le hl.le) hl.le,
      mul_nonneg (mul_nonneg hl.le hl.le) (sub_nonneg.2 h1), sq_nonneg (l^2 - 0.1),
      mul_nonneg hl.le (sub_nonneg.2 h1)]
  have : PP l X - PP l x = (X - x) * ((l^4 + (1/4 + 3*0.4345) * l^2 + 3*0.4345/2) - 0.4345/2*(4*l^3 + l) * (X + x)
      + 0.4345/2*(4*l^4 + l^2) * (X^2 + X*x + x^2)) := by unfold PP; ring
  nlinarith [mul_nonneg (sub_nonneg.2 hxX) hb]

lemma qt (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 0.3466) :
    -1 + (t^2 + (1/4 + 3*0.4345) * t + 3*0.4345/2) / 1.0841^3
      - 0.4345/2*(4*t^3 + t^2) / (1.0841^3)^2
      + 0.4345/2*(4*t^5 + t^4) / (1.0841^3)^3 < 0 := by
  have hd : 0 ≤ 0.3466 - t := by linarith
  have h2 := mul_nonneg (mul_nonneg hd h0) hd
  have h3 := mul_nonneg hd h0
  have h4 := mul_nonneg hd (pow_nonneg h0 2)
  have h5 := mul_nonneg hd (pow_nonneg h0 3)
  have h6 := mul_nonneg hd (pow_nonneg h0 4)
  ring_nf at *
  norm_num at *
  linarith

lemma regI (l X : ℝ) (hl : 0 < l) (hl2 : l ≤ 0.5887) (hX : X * 1.0841^3 = l^3) : PP l X < 0 := by
  have hl3 : 0 < l^3 := by positivity
  have : X = l^3 / 1.0841^3 := by field_simp; linarith
  have hQ : -1 + (l^4 + (1/4 + 3*0.4345) * l^2 + 3*0.4345/2) / 1.0841^3
      - 0.4345/2*(4*l^3 + l) * l^3 / (1.0841^3)^2
      + 0.4345/2*(4*l^4 + l^2) * l^6 / (1.0841^3)^3 < 0 := by
    have ht := qt (l^2) (by positivity) (by nlinarith)
    have e2 : (l^4 + (1/4 + 3*0.4345) * l^2 + 3*0.4345/2) / 1.0841^3
      - 0.4345/2*(4*l^3 + l) * l^3 / (1.0841^3)^2
      + 0.4345/2*(4*l^4 + l^2) * l^6 / (1.0841^3)^3 = ((l^2)^2 + (1/4 + 3*0.4345) * l^2 + 3*0.4345/2) / 1.0841^3
      - 0.4345/2*(4*(l^2)^3 + (l^2)^2) / (1.0841^3)^2
      + 0.4345/2*(4*(l^2)^5 + (l^2)^4) / (1.0841^3)^3 := by ring
    linarith
  have e : PP l X = l^3 * (-1 + (l^4 + (1/4 + 3*0.4345) * l^2 + 3*0.4345/2) / 1.0841^3
      - 0.4345/2*(4*l^3 + l) * l^3 / (1.0841^3)^2
      + 0.4345/2*(4*l^4 + l^2) * l^6 / (1.0841^3)^3) := by
    rw [this]; unfold PP; field_simp
  rw [e]; exact mul_neg_of_pos_of_neg hl3 hQ

lemma regII (l : ℝ) (hl : 0.5887 ≤ l) (hl2 : l ≤ 3.12) : PP l 0.16013 < 0 := by
  unfold PP
  nlinarith [mul_nonneg (sub_nonneg.2 hl) (sub_nonneg.2 hl2), pow_pos (show (0:ℝ) < l by linarith) 2, pow_pos (show (0:ℝ) < l by linarith) 3, pow_pos (show (0:ℝ) < l by linarith) 4]

lemma regIII (l : ℝ) (hl : 3.12 ≤ l) : PP l (1/(2*l)) < 0 := by
  have hp : 0 < l := by linarith
  unfold PP
  have : (1:ℝ)/(2*l) = (2*l)⁻¹ := by simp
  field_simp
  nlinarith [pow_pos hp 2, pow_pos hp 3, pow_pos hp 4, pow_pos hp 5, pow_pos hp 6, pow_pos hp 7]

lemma main_poly (l x : ℝ) (hl : 0 < l) (hx : 0 < x) (hx1 : x ≤ 0.16013)
    (hx2 : x * 1.0841^3 ≤ l^3) (hx3 : 2 * l * x ≤ 1) : PP l x < 0 := by
  rcases le_or_gt l 0.5887 with h | h
  · have hX : (l^3 / 1.0841^3) * 1.0841^3 = l^3 := by field_simp
    have hxX : x ≤ l^3 / 1.0841^3 := by
      rw [le_div_iff₀ (by norm_num)]; exact hx2
    have hl4 : 2 * l * (l^3 / 1.0841^3) ≤ 1 := by
      have : l^4 ≤ 0.5887^4 := pow_le_pow_left₀ hl.le h 4
      have e : 2 * l * (l^3 / 1.0841^3) = 2 * l^4 / 1.0841^3 := by ring
      rw [e, div_le_one (by norm_num)]; norm_num at this ⊢; linarith
    exact lt_of_le_of_lt (mono l x _ hl hx.le hxX hl4) (regI l _ hl h hX)
  · rcases le_or_gt l 3.12 with h2 | h2
    · have hl4 : 2 * l * 0.16013 ≤ 1 := by nlinarith
      exact lt_of_le_of_lt (mono l x _ hl hx.le hx1 hl4) (regII l h.le h2)
    · have hxX : x ≤ 1 / (2 * l) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have hl4 : 2 * l * (1 / (2 * l)) ≤ 1 := by field_simp; exact le_refl _
      exact lt_of_le_of_lt (mono l x _ hl hx.le hxX hl4) (regIII l h2.le)

lemma eta_eq (n : ℕ) (hn : 0 < n) (l : ℝ) (hl : 0 < l) :
    eta n l = PP l ((n : ℝ) ^ (-(1 / 2 : ℝ))) / l^3 := by
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  set x := (n : ℝ) ^ (-(1 / 2 : ℝ)) with hx
  have h1 : (n:ℝ) ^ (-(1:ℝ)) = x^2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have h3 : (n:ℝ) ^ (-(3/2:ℝ)) = x^3 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  unfold eta mu PP
  rw [h1, h3, ← hx]
  field_simp
  ring

end MassartDKW.Tight.EtaNeg

theorem solution (n : ℕ) (hn : 39 ≤ n) (l : ℝ)
    (hl1 : 1.0841 * (n : ℝ) ^ (-(1 / 6 : ℝ)) ≤ l) (hl2 : l ≤ Real.sqrt n / 2) :
    MassartDKW.Tight.eta n l < 0 := by
  have hn' : (39:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hr : 0 < (n : ℝ) ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hn0 _
  have hl : 0 < l := lt_of_lt_of_le (by positivity) hl1
  set x := (n : ℝ) ^ (-(1 / 2 : ℝ)) with hx
  have hxp : 0 < x := Real.rpow_pos_of_pos hn0 _
  have hxx : x ^ 2 = 1 / n := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    rw [Real.rpow_neg_one]
  have hx1 : x ≤ 0.16013 := by
    by_contra hc
    push_neg at hc
    have : (0.16013:ℝ)^2 < x^2 := by nlinarith
    rw [hxx] at this
    have h39 : 1 / (n:ℝ) ≤ 1 / 39 := one_div_le_one_div_of_le (by norm_num) hn'
    norm_num at this h39; linarith
  have hr3 : ((n : ℝ) ^ (-(1 / 6 : ℝ))) ^ 3 = x := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hx2 : x * 1.0841^3 ≤ l^3 := by
    have : (1.0841 * (n : ℝ) ^ (-(1 / 6 : ℝ)))^3 ≤ l^3 :=
      pow_le_pow_left₀ (by positivity) hl1 3
    rw [mul_pow, hr3] at this; linarith
  have hsx : x * Real.sqrt n = 1 := by
    rw [hx, Real.sqrt_eq_rpow, ← Real.rpow_add hn0]; norm_num
  have hx3 : 2 * l * x ≤ 1 := by
    have : 2 * l ≤ Real.sqrt n := by linarith
    nlinarith
  have hP := MassartDKW.Tight.EtaNeg.main_poly l x hl hxp hx1 hx2 hx3
  rw [MassartDKW.Tight.EtaNeg.eta_eq n (by omega) l hl]
  exact div_neg_of_neg_of_pos hP (by positivity)
