-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_arith_quartic_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:16:25.944961+00:00
-- url     : https://prove2.me/submissions/e687c4d1-6af9-42f5-a894-6ff5e6ed17d1

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u

namespace PriorAgnosticAgg

namespace A4Sand

/-- the cubic multiplier `φ(x) = -y - y² - 2y³`, `y = x - 1/2` -/
noncomputable def phi4 (x : ℝ) : ℝ := -(x - 1 / 2) - (x - 1 / 2) ^ 2 - 2 * (x - 1 / 2) ^ 3

lemma phi4_abs {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |phi4 x| ≤ 1 := by
  obtain ⟨h0, h1⟩ := hx
  have hy1 : -(1/2 : ℝ) ≤ x - 1 / 2 := by linarith
  have hy2 : x - 1 / 2 ≤ 1 / 2 := by linarith
  have hsq : (x - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
  unfold phi4
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - 1 / 2), mul_nonneg (sub_nonneg.2 hy2) (sq_nonneg (x - 1/2)),
    mul_nonneg (by linarith : (0:ℝ) ≤ x - 1 / 2 + 1 / 2) (sq_nonneg (x - 1/2))]

lemma measurable_phi4 : Measurable phi4 := by
  unfold phi4; fun_prop

/-- the `q = 0` half: `1/4 - φ(a)a - φ(b)b = a⁴ + b⁴ + 1/8 + (a-½)⁴ + (b-½)⁴` -/
lemma q0 (a b : ℝ) : a ^ 4 + b ^ 4 + 1 / 8 ≤ 1 / 4 - phi4 a * a - phi4 b * b := by
  have e : 1 / 4 - phi4 a * a - phi4 b * b = a ^ 4 + b ^ 4 + 1 / 8 + (a - 1/2) ^ 4 + (b - 1/2) ^ 4 := by
    unfold phi4; ring
  rw [e]
  have h1 : 0 ≤ (a - 1/2) ^ 4 := by positivity
  have h2 : 0 ≤ (b - 1/2) ^ 4 := by positivity
  linarith

/-- the `q = 1` half for the arithmetic mean -/
lemma q1 (a b : ℝ) : (1 - (a + b) / 2) ^ 2 ≤ 1 / 4 + phi4 a * (1 - a) + phi4 b * (1 - b) := by
  have e : 1 / 4 + phi4 a * (1 - a) + phi4 b * (1 - b) - (1 - (a + b) / 2) ^ 2 =
      (a - b) ^ 2 / 4 + 2 * ((a - 1/2) ^ 2) ^ 2 + 2 * ((b - 1/2) ^ 2) ^ 2 := by
    unfold phi4; ring
  nlinarith [sq_nonneg (a - b), sq_nonneg ((a - 1/2) ^ 2), sq_nonneg ((b - 1/2) ^ 2)]

/-- `M₄² ≤ a⁴ + b⁴ + 1/8` (AM–GM: `√X ≤ 2X + 1/8`) -/
lemma m4_sq (a b : ℝ) : (((a ^ 4 + b ^ 4) / 2) ^ (1/4 : ℝ)) ^ 2 ≤ a ^ 4 + b ^ 4 + 1 / 8 := by
  set X := (a ^ 4 + b ^ 4) / 2 with hX
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have e : (X ^ (1/4 : ℝ)) ^ 2 = Real.sqrt X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0, Real.sqrt_eq_rpow]; norm_num
  rw [e]
  have hs := Real.sq_sqrt hX0
  nlinarith [sq_nonneg (Real.sqrt X - 1 / 4)]

lemma m4_le_one {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    ((a ^ 4 + b ^ 4) / 2) ^ (1/4 : ℝ) ≤ 1 := by
  have h4a : a ^ 4 ≤ 1 := pow_le_one₀ ha.1 ha.2
  have h4b : b ^ 4 ≤ 1 := pow_le_one₀ hb.1 hb.2
  exact Real.rpow_le_one (by positivity) (by linarith) (by norm_num)

end A4Sand

/-- **Aggregators between the arithmetic mean and the quartic mean are general-minimax.** -/
theorem RegGen_arith_quartic_sandwich_aux (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      (x₁ + x₂) / 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ ((x₁ ^ 4 + x₂ ^ 4) / 2) ^ (1 / 4 : ℝ)) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
  have hf : IsAggFn f := by
    intro a ha b hb
    obtain ⟨h1, h2⟩ := hsand a ha b hb
    exact ⟨le_trans (by linarith [ha.1, hb.1]) h1, h2.trans (A4Sand.m4_le_one ha hb)⟩
  refine le_antisymm ((RegGen_multiplier_certificate.{u}).1 f A4Sand.phi4 1 hf hfm
    A4Sand.measurable_phi4 (fun x hx => A4Sand.phi4_abs hx) ?_) ?_
  · intro a ha b hb
    obtain ⟨h1, h2⟩ := hsand a ha b hb
    have hf0 : 0 ≤ f a b := le_trans (by linarith [ha.1, hb.1]) h1
    have hf1 : f a b ≤ 1 := h2.trans (A4Sand.m4_le_one ha hb)
    constructor
    · exact ((pow_le_pow_left₀ hf0 h2 2).trans (A4Sand.m4_sq a b)).trans (A4Sand.q0 a b)
    · have k1 : 0 ≤ 1 - f a b := by linarith
      have k2 : 1 - f a b ≤ 1 - (a + b) / 2 := by linarith
      exact (pow_le_pow_left₀ k1 k2 2).trans (A4Sand.q1 a b)
  · have hm : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨h1, h2⟩ := hsand _ hm _ hm
    have hs : (((1 / 2 : ℝ) ^ 4 + (1 / 2) ^ 4) / 2) ^ (1 / 4 : ℝ) = 1 / 2 := by
      rw [show ((1 / 2 : ℝ) ^ 4 + (1 / 2) ^ 4) / 2 = (1 / 2) ^ (4 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hs] at h2
    have e : f (1 / 2) (1 / 2) = 1 / 2 := by norm_num at h1 h2; linarith
    have h := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
    rw [e]; norm_num

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hsand : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      (x₁ + x₂) / 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ ((x₁ ^ 4 + x₂ ^ 4) / 2) ^ (1 / 4 : ℝ)) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) :=
  RegGen_arith_quartic_sandwich_aux.{u} f hfm hsand
