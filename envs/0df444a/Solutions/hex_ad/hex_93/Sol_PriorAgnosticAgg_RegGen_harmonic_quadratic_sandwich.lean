-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_harmonic_quadratic_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:53:10.454055+00:00
-- url     : https://prove2.me/submissions/9399954d-d6bf-4426-8c44-df922893aade

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u
namespace PriorAgnosticAgg

namespace H2Sand



set_option maxHeartbeats 1000000 in
lemma polyK_lo (s d : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (hd : 0 ≤ d) (hL : d ≤ s ^ 2 / 4) :
    0 ≤ 6*d^2*s^2 - 4*d^2 + 9*d*s^4 - 45*d*s^3/2 + 35*d*s^2/2 - 4*d*s + 3*s^6/8 - 15*s^5/8 + 29*s^4/8 - 25*s^3/8 + s^2 := by
  have hA : 0 ≤ s := h0
  have hB : 0 ≤ 1 - s := by linarith
  have hb0 : 0 ≤ 3*s^6/8 - 15*s^5/8 + 29*s^4/8 - 25*s^3/8 + s^2 := by
    have hf0 : 0 ≤ (s - 1) ^ 2 := by positivity
    have hf1 : 0 ≤ s ^ 2 := pow_nonneg h0 2
    have hg2 : 0 < 3*s^2 - 9*s + 8 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 1/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf2 : 0 ≤ (3*s^2 - 9*s + 8) := hg2.le
    have e : 3*s^6/8 - 15*s^5/8 + 29*s^4/8 - 25*s^3/8 + s^2 = (1/8) * ((s - 1) ^ 2) * (s ^ 2) * (3*s^2 - 9*s + 8) := by ring
    rw [e]; exact (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/8) hf0) hf1) hf2)
  have hb1 : 0 ≤ 3*s^6/2 - 75*s^5/16 + 93*s^4/16 - 29*s^3/8 + s^2 := by
    have hf0 : 0 ≤ (1 - s) ^ 1 := pow_nonneg (by linarith) 1
    have hf1 : 0 ≤ s ^ 2 := pow_nonneg h0 2
    have hg2 : 0 < -24*s^3 + 51*s^2 - 42*s + 16 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 1/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf2 : 0 ≤ (-24*s^3 + 51*s^2 - 42*s + 16) := hg2.le
    have e : 3*s^6/2 - 75*s^5/16 + 93*s^4/16 - 29*s^3/8 + s^2 = (1/16) * ((1 - s) ^ 1) * (s ^ 2) * (-24*s^3 + 51*s^2 - 42*s + 16) := by ring
    rw [e]; exact (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/16) hf0) hf1) hf2)
  have hb2 : 0 ≤ 3*s^6 - 15*s^5/2 + 31*s^4/4 - 33*s^3/8 + s^2 := by
    have hf0 : 0 ≤ s ^ 2 := pow_nonneg h0 2
    have hg1 : 0 < 24*s^4 - 60*s^3 + 62*s^2 - 33*s + 8 := by nlinarith [mul_nonneg hA hB, mul_nonneg (mul_nonneg hA hB) hA, mul_nonneg (mul_nonneg hA hB) hB, mul_nonneg (mul_nonneg hA hA) hA, mul_nonneg (mul_nonneg hB hB) hB, sq_nonneg (s - 1/2), mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB), mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hA, mul_nonneg (mul_nonneg (mul_nonneg hA hB) (mul_nonneg hA hB)) hB]
    have hf1 : 0 ≤ (24*s^4 - 60*s^3 + 62*s^2 - 33*s + 8) := hg1.le
    have e : 3*s^6 - 15*s^5/2 + 31*s^4/4 - 33*s^3/8 + s^2 = (1/8) * (s ^ 2) * (24*s^4 - 60*s^3 + 62*s^2 - 33*s + 8) := by ring
    rw [e]; exact (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/8) hf0) hf1)
  have hLd : 0 ≤ s ^ 2 / 4 - d := by linarith
  have eB : (s ^ 2 / 4) ^ 2 * (6*d^2*s^2 - 4*d^2 + 9*d*s^4 - 45*d*s^3/2 + 35*d*s^2/2 - 4*d*s + 3*s^6/8 - 15*s^5/8 + 29*s^4/8 - 25*s^3/8 + s^2) = 1 * (3*s^6/8 - 15*s^5/8 + 29*s^4/8 - 25*s^3/8 + s^2) * d ^ 0 * (s ^ 2 / 4 - d) ^ 2 + 2 * (3*s^6/2 - 75*s^5/16 + 93*s^4/16 - 29*s^3/8 + s^2) * d ^ 1 * (s ^ 2 / 4 - d) ^ 1 + 1 * (3*s^6 - 15*s^5/2 + 31*s^4/4 - 33*s^3/8 + s^2) * d ^ 2 * (s ^ 2 / 4 - d) ^ 0 := by ring
  have hR : 0 ≤ 1 * (3*s^6/8 - 15*s^5/8 + 29*s^4/8 - 25*s^3/8 + s^2) * d ^ 0 * (s ^ 2 / 4 - d) ^ 2 + 2 * (3*s^6/2 - 75*s^5/16 + 93*s^4/16 - 29*s^3/8 + s^2) * d ^ 1 * (s ^ 2 / 4 - d) ^ 1 + 1 * (3*s^6 - 15*s^5/2 + 31*s^4/4 - 33*s^3/8 + s^2) * d ^ 2 * (s ^ 2 / 4 - d) ^ 0 := by positivity
  rcases eq_or_lt_of_le (by positivity : (0:ℝ) ≤ s ^ 2 / 4) with hz | hz
  · have hd0 : d = 0 := le_antisymm (by linarith) hd
    have eq0 : 6*d^2*s^2 - 4*d^2 + 9*d*s^4 - 45*d*s^3/2 + 35*d*s^2/2 - 4*d*s + 3*s^6/8 - 15*s^5/8 + 29*s^4/8 - 25*s^3/8 + s^2 = 3*s^6/8 - 15*s^5/8 + 29*s^4/8 - 25*s^3/8 + s^2 := by rw [hd0]; ring
    rw [eq0]; exact hb0
  · rw [← eB] at hR
    exact (mul_nonneg_iff_of_pos_left (pow_pos hz 2)).1 hR


lemma polyK_hi (s d : ℝ) (h1 : 1 ≤ s) (h2 : s ≤ 2) (hd : 0 ≤ d) : 0 ≤ 6*d^2*s^2 - 4*d^2 + 9*d*s^4 - 45*d*s^3/2 + 35*d*s^2/2 - 4*d*s + 3*s^6/8 - 15*s^5/8 + 29*s^4/8 - 25*s^3/8 + s^2 := by
  have e : 6*d^2*s^2 - 4*d^2 + 9*d*s^4 - 45*d*s^3/2 + 35*d*s^2/2 - 4*d*s + 3*s^6/8 - 15*s^5/8 + 29*s^4/8 - 25*s^3/8 + s^2 = s ^ 2 * (s - 1) ^ 2 * (3 * s ^ 2 - 9 * s + 8) / 8 +
      s * (s - 1) * (18 * s ^ 2 - 27 * s + 8) / 2 * d + 2 * (3 * s ^ 2 - 2) * d ^ 2 := by ring
  rw [e]
  have hs0 : 0 ≤ s := by linarith
  have hs1 : 0 ≤ s - 1 := by linarith
  have hc2 : 0 < 3 * s ^ 2 - 2 := by nlinarith
  have hq : 0 < 3 * s ^ 2 - 9 * s + 8 := by nlinarith [sq_nonneg (s - 3 / 2)]
  have hc0 : 0 ≤ s ^ 2 * (s - 1) ^ 2 * (3 * s ^ 2 - 9 * s + 8) / 8 := by positivity
  rcases le_total s (9 / 8) with h98 | h98
  · -- complete the square
    have hin : 0 ≤ (3 * s ^ 2 - 9 * s + 8) * (3 * s ^ 2 - 2) - (18 * s ^ 2 - 27 * s + 8) ^ 2 / 4 := by
      nlinarith [mul_nonneg hs1 (by linarith : (0:ℝ) ≤ 9 / 8 - s)]
    have key : 4 * (2 * (3 * s ^ 2 - 2)) * (s ^ 2 * (s - 1) ^ 2 * (3 * s ^ 2 - 9 * s + 8) / 8 +
        s * (s - 1) * (18 * s ^ 2 - 27 * s + 8) / 2 * d + 2 * (3 * s ^ 2 - 2) * d ^ 2) =
        (2 * (2 * (3 * s ^ 2 - 2)) * d + s * (s - 1) * (18 * s ^ 2 - 27 * s + 8) / 2) ^ 2 +
        s ^ 2 * (s - 1) ^ 2 * ((3 * s ^ 2 - 9 * s + 8) * (3 * s ^ 2 - 2) - (18 * s ^ 2 - 27 * s + 8) ^ 2 / 4) := by
      ring
    have hR : 0 ≤ (2 * (2 * (3 * s ^ 2 - 2)) * d + s * (s - 1) * (18 * s ^ 2 - 27 * s + 8) / 2) ^ 2 +
        s ^ 2 * (s - 1) ^ 2 * ((3 * s ^ 2 - 9 * s + 8) * (3 * s ^ 2 - 2) - (18 * s ^ 2 - 27 * s + 8) ^ 2 / 4) := by
      have := mul_nonneg (mul_nonneg (sq_nonneg s) (sq_nonneg (s - 1))) hin
      positivity
    rw [← key] at hR
    exact (mul_nonneg_iff_of_pos_left (by positivity : (0:ℝ) < 4 * (2 * (3 * s ^ 2 - 2)))).1 hR
  · have hc1 : 0 ≤ 18 * s ^ 2 - 27 * s + 8 := by nlinarith
    have : 0 ≤ s * (s - 1) * (18 * s ^ 2 - 27 * s + 8) / 2 * d := by
      have := mul_nonneg (mul_nonneg (mul_nonneg hs0 hs1) hc1) hd
      linarith
    have : 0 ≤ 2 * (3 * s ^ 2 - 2) * d ^ 2 := by positivity
    linarith

lemma polyK_all (s d : ℝ) (h0 : 0 ≤ s) (h2 : s ≤ 2) (hd : 0 ≤ d) (hL1 : d ≤ s ^ 2 / 4) :
    0 ≤ 6*d^2*s^2 - 4*d^2 + 9*d*s^4 - 45*d*s^3/2 + 35*d*s^2/2 - 4*d*s + 3*s^6/8 - 15*s^5/8 + 29*s^4/8 - 25*s^3/8 + s^2 := by
  rcases le_total s 1 with h | h
  · exact polyK_lo s d h0 h hd hL1
  · exact polyK_hi s d h h2 hd

lemma polyM_all (s d : ℝ) (hd : 0 ≤ d) : 0 ≤ 6*d^2 + 9*d*s^2 - 27*d*s/2 + 11*d/2 + 3*s^4/8 - 9*s^3/8 + 11*s^2/8 - 7*s/8 + 1/4 := by
  have e : 6*d^2 + 9*d*s^2 - 27*d*s/2 + 11*d/2 + 3*s^4/8 - 9*s^3/8 + 11*s^2/8 - 7*s/8 + 1/4 = (s - 1) ^ 2 * (3 * s ^ 2 - 3 * s + 2) / 8 + (18 * s ^ 2 - 27 * s + 11) / 2 * d + 6 * d ^ 2 := by
    ring
  rw [e]
  have h1 : 0 < 3 * s ^ 2 - 3 * s + 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have h2 : 0 < 18 * s ^ 2 - 27 * s + 11 := by nlinarith [sq_nonneg (s - 3 / 4)]
  positivity

noncomputable def qphi (x : ℝ) : ℝ := (1 - 2 * x) * (7 - 12 * (x * (1 - x))) / 8

lemma qphi_abs {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |qphi x| ≤ 1 := by
  have hw : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (sub_nonneg.2 hx.2)
  have hw1 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  unfold qphi
  rw [abs_div, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 7 - 12 * (x * (1 - x))), abs_of_pos (by norm_num : (0:ℝ) < 8),
    div_le_iff₀ (by norm_num : (0:ℝ) < 8)]
  have h12 : |1 - 2 * x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  nlinarith [abs_nonneg (1 - 2 * x)]

lemma measurable_qphi : Measurable qphi := by
  unfold qphi; fun_prop

lemma q0M {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    (a ^ 2 + b ^ 2) / 2 ≤ 1 / 4 - qphi a * a - qphi b * b := by
  have key := polyM_all (a + b) ((a - b) ^ 2 / 4) (by positivity)
  have e : 1 / 4 - qphi a * a - qphi b * b - (a ^ 2 + b ^ 2) / 2 = 6*((a - b) ^ 2 / 4)^2 + 9*((a - b) ^ 2 / 4)*(a + b)^2 - 27*((a - b) ^ 2 / 4)*(a + b)/2 + 11*((a - b) ^ 2 / 4)/2 + 3*(a + b)^4/8 - 9*(a + b)^3/8 + 11*(a + b)^2/8 - 7*(a + b)/8 + 1/4 := by
    unfold qphi; ring
  linarith

lemma q1H {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    (1 - 2 * a * b / (a + b)) ^ 2 ≤ 1 / 4 + qphi a * (1 - a) + qphi b * (1 - b) := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  rcases eq_or_lt_of_le (add_nonneg a0 b0) with hs | hs
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    subst ha' hb'; norm_num [qphi]
  · have key := polyK_all (a + b) ((a - b) ^ 2 / 4) (by linarith) (by linarith) (by positivity)
      (by nlinarith [mul_nonneg a0 b0])
    have e2 : 1 / 4 + qphi a * (1 - a) + qphi b * (1 - b) - (1 - 2 * a * b / (a + b)) ^ 2 =
        (6*((a - b) ^ 2 / 4)^2*(a + b)^2 - 4*((a - b) ^ 2 / 4)^2 + 9*((a - b) ^ 2 / 4)*(a + b)^4 - 45*((a - b) ^ 2 / 4)*(a + b)^3/2 + 35*((a - b) ^ 2 / 4)*(a + b)^2/2 - 4*((a - b) ^ 2 / 4)*(a + b) + 3*(a + b)^6/8 - 15*(a + b)^5/8 + 29*(a + b)^4/8 - 25*(a + b)^3/8 + (a + b)^2) / (a + b) ^ 2 := by
      unfold qphi; field_simp; ring
    have : 0 ≤ 1 / 4 + qphi a * (1 - a) + qphi b * (1 - b) - (1 - 2 * a * b / (a + b)) ^ 2 := by
      rw [e2]; positivity
    linarith

lemma harm_nonneg {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ 2 * a * b / (a + b) := by
  have := ha.1; have := hb.1; positivity

lemma qm_le_one {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    Real.sqrt ((a ^ 2 + b ^ 2) / 2) ≤ 1 := by
  rw [Real.sqrt_le_one]; nlinarith [ha.1, ha.2, hb.1, hb.2]

end H2Sand

theorem RegGen_harmonic_quadratic_sandwich_aux (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      2 * x₁ * x₂ / (x₁ + x₂) ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ Real.sqrt ((x₁ ^ 2 + x₂ ^ 2) / 2)) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
  have hf : IsAggFn f := by
    intro a ha b hb
    obtain ⟨h1, h2⟩ := hsand a ha b hb
    exact ⟨(H2Sand.harm_nonneg ha hb).trans h1, h2.trans (H2Sand.qm_le_one ha hb)⟩
  refine le_antisymm ((RegGen_multiplier_certificate.{u}).1 f H2Sand.qphi 1 hf hfm
    H2Sand.measurable_qphi (fun x hx => H2Sand.qphi_abs hx) ?_) ?_
  · intro a ha b hb
    obtain ⟨h1, h2⟩ := hsand a ha b hb
    have hf0 : 0 ≤ f a b := (H2Sand.harm_nonneg ha hb).trans h1
    have hf1 : f a b ≤ 1 := h2.trans (H2Sand.qm_le_one ha hb)
    constructor
    · have hsq : Real.sqrt ((a ^ 2 + b ^ 2) / 2) ^ 2 = (a ^ 2 + b ^ 2) / 2 := Real.sq_sqrt (by positivity)
      have := pow_le_pow_left₀ hf0 h2 2
      rw [hsq] at this
      exact this.trans (H2Sand.q0M ha hb)
    · have k1 : 0 ≤ 1 - f a b := by linarith
      have k2 : 1 - f a b ≤ 1 - 2 * a * b / (a + b) := by linarith
      exact (pow_le_pow_left₀ k1 k2 2).trans (H2Sand.q1H ha hb)
  · have hm : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨h1, h2⟩ := hsand _ hm _ hm
    have hs : Real.sqrt (((1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2) / 2) = 1 / 2 := by
      rw [show ((1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2) / 2 = (1 / 2) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hs] at h2
    have e : f (1 / 2) (1 / 2) = 1 / 2 := by norm_num at h1 h2; linarith
    have h := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
    rw [e]; norm_num

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      2 * x₁ * x₂ / (x₁ + x₂) ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ Real.sqrt ((x₁ ^ 2 + x₂ ^ 2) / 2)) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) :=
  RegGen_harmonic_quadratic_sandwich_aux.{u} f hfm hsand
