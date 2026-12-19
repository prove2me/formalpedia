-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_weighted_quartic_band
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:41:52.167475+00:00
-- url     : https://prove2.me/submissions/ff88a2d0-708e-4622-b061-a147405d06da

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_5e.hex_71.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate_two
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u

namespace PriorAgnosticAgg

namespace WBand4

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

lemma g_id (x : ℝ) : 1 / 4 - 2 * phi4 x * x = 2 * x ^ 4 + 1 / 8 + 2 * (x - 1 / 2) ^ 4 := by
  unfold phi4; ring

lemma h_id (x : ℝ) : 1 / 4 + 2 * phi4 x * (1 - x) = (1 - x) ^ 2 + 4 * (x - 1 / 2) ^ 4 := by
  unfold phi4; ring

lemma nonneg_S {w a b : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : 0 ≤ w * a ^ 2 + (1 - w) * b ^ 2 := by
  have := mul_nonneg hw0 (sq_nonneg a); have := mul_nonneg (sub_nonneg.2 hw1) (sq_nonneg b); linarith

lemma nonneg_Z {w a b : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : 0 ≤ w * a ^ 4 + (1 - w) * b ^ 4 := by
  have := mul_nonneg hw0 (by positivity : (0:ℝ) ≤ a ^ 4); have := mul_nonneg (sub_nonneg.2 hw1) (by positivity : (0:ℝ) ≤ b ^ 4)
  linarith

lemma Z_le_one {w a b : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) : w * a ^ 4 + (1 - w) * b ^ 4 ≤ 1 := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  have : a ^ 4 ≤ 1 := pow_le_one₀ a0 a1
  have : b ^ 4 ≤ 1 := pow_le_one₀ b0 b1
  nlinarith

lemma S_le_one {w a b : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) : Real.sqrt (w * a ^ 2 + (1 - w) * b ^ 2) ≤ 1 := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  rw [Real.sqrt_le_one]
  have : a ^ 2 ≤ 1 := by nlinarith
  have : b ^ 2 ≤ 1 := by nlinarith
  nlinarith

end WBand4

/-- **Weighted quartic band**: for any weight `w ∈ [0,1]`, every measurable aggregator with
`1 - √(w(1-x₁)² + (1-w)(1-x₂)²) ≤ f(x₁,x₂) ≤ (w x₁⁴ + (1-w) x₂⁴)^{1/4}` is general-minimax; in particular
the weighted quartic mean is. -/
theorem RegGen_weighted_quartic_band_aux (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        1 - Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) ≤ f x₁ x₂ ∧
        f x₁ x₂ ≤ Real.sqrt (Real.sqrt (w * x₁ ^ 4 + (1 - w) * x₂ ^ 4))) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) ∧
    RegGen.{u} (fun x₁ x₂ => Real.sqrt (Real.sqrt (w * x₁ ^ 4 + (1 - w) * x₂ ^ 4)))
      = ((1 / 4 : ℝ) : EReal) := by
  have main : ∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        1 - Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) ≤ f x₁ x₂ ∧
        f x₁ x₂ ≤ Real.sqrt (Real.sqrt (w * x₁ ^ 4 + (1 - w) * x₂ ^ 4))) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
    intro f hfm hband
    have hf : IsAggFn f := by
      intro a ha b hb
      obtain ⟨l, r⟩ := hband a ha b hb
      have ha' : 1 - a ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
      have hb' : 1 - b ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
      refine ⟨by linarith [WBand4.S_le_one hw0 hw1 ha' hb'], r.trans ?_⟩
      rw [Real.sqrt_le_one, Real.sqrt_le_one]; exact WBand4.Z_le_one hw0 hw1 ha hb
    refine le_antisymm (RegGen_multiplier_certificate_two.{u} f (fun x => 2 * w * WBand4.phi4 x)
      (fun x => 2 * (1 - w) * WBand4.phi4 x) 2 (1 / 4) hf hfm
      (measurable_const.mul WBand4.measurable_phi4) (measurable_const.mul WBand4.measurable_phi4) ?_ ?_ ?_) ?_
    · intro x hx
      have := WBand4.phi4_abs hx
      rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * w)]
      nlinarith [abs_nonneg (WBand4.phi4 x)]
    · intro x hx
      have := WBand4.phi4_abs hx
      rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * (1 - w))]
      nlinarith [abs_nonneg (WBand4.phi4 x)]
    · intro a ha b hb
      obtain ⟨l, r⟩ := hband a ha b hb
      obtain ⟨f0, f1⟩ := hf a ha b hb
      have hZ := WBand4.nonneg_Z (a := a) (b := b) hw0 hw1
      have hS' := WBand4.nonneg_S (a := 1 - a) (b := 1 - b) hw0 hw1
      constructor
      · -- f² ≤ √Z ≤ 2Z + 1/8 ≤ RHS
        have h1 : f a b ^ 2 ≤ Real.sqrt (w * a ^ 4 + (1 - w) * b ^ 4) := by
          have := pow_le_pow_left₀ f0 r 2
          rwa [Real.sq_sqrt (Real.sqrt_nonneg _)] at this
        have h2 : Real.sqrt (w * a ^ 4 + (1 - w) * b ^ 4) ≤ 2 * (w * a ^ 4 + (1 - w) * b ^ 4) + 1 / 8 := by
          have e := Real.sq_sqrt hZ
          nlinarith [sq_nonneg (Real.sqrt (w * a ^ 4 + (1 - w) * b ^ 4) - 1 / 4)]
        have e : 1 / 4 - 2 * w * WBand4.phi4 a * a - 2 * (1 - w) * WBand4.phi4 b * b =
            w * (1 / 4 - 2 * WBand4.phi4 a * a) + (1 - w) * (1 / 4 - 2 * WBand4.phi4 b * b) := by ring
        rw [e, WBand4.g_id, WBand4.g_id]
        have : 0 ≤ w * (a - 1 / 2) ^ 4 := mul_nonneg hw0 (by positivity)
        have : 0 ≤ (1 - w) * (b - 1 / 2) ^ 4 := mul_nonneg (sub_nonneg.2 hw1) (by positivity)
        nlinarith
      · have h1 : (1 - f a b) ^ 2 ≤ w * (1 - a) ^ 2 + (1 - w) * (1 - b) ^ 2 := by
          have := pow_le_pow_left₀ (by linarith) (show 1 - f a b ≤ Real.sqrt (w * (1 - a) ^ 2 + (1 - w) * (1 - b) ^ 2)
            by linarith) 2
          rwa [Real.sq_sqrt hS'] at this
        have e : 1 / 4 + 2 * w * WBand4.phi4 a * (1 - a) + 2 * (1 - w) * WBand4.phi4 b * (1 - b) =
            w * (1 / 4 + 2 * WBand4.phi4 a * (1 - a)) + (1 - w) * (1 / 4 + 2 * WBand4.phi4 b * (1 - b)) := by ring
        rw [e, WBand4.h_id, WBand4.h_id]
        have : 0 ≤ w * (a - 1 / 2) ^ 4 := mul_nonneg hw0 (by positivity)
        have : 0 ≤ (1 - w) * (b - 1 / 2) ^ 4 := mul_nonneg (sub_nonneg.2 hw1) (by positivity)
        nlinarith
    · have hm : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
      obtain ⟨l, r⟩ := hband _ hm _ hm
      have e1 : w * (1 - 1 / 2 : ℝ) ^ 2 + (1 - w) * (1 - 1 / 2) ^ 2 = (1 / 2) ^ 2 := by ring
      have e2 : w * (1 / 2 : ℝ) ^ 4 + (1 - w) * (1 / 2) ^ 4 = ((1 / 2) ^ 2) ^ 2 := by ring
      rw [e1, Real.sqrt_sq (by norm_num)] at l
      rw [e2, Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at r
      have e : f (1 / 2) (1 / 2) = 1 / 2 := by linarith
      have h := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
      refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
      rw [e]; norm_num
  refine ⟨main, main _ ?_ ?_⟩
  · have : Continuous (Function.uncurry fun x₁ x₂ : ℝ =>
        Real.sqrt (Real.sqrt (w * x₁ ^ 4 + (1 - w) * x₂ ^ 4))) := by
      unfold Function.uncurry; fun_prop
    exact this.measurable
  · intro x₁ h₁ x₂ h₂
    refine ⟨?_, le_rfl⟩
    have hA0 : 0 ≤ w * x₁ + (1 - w) * x₂ := by
      have := mul_nonneg hw0 h₁.1; have := mul_nonneg (sub_nonneg.2 hw1) h₂.1; linarith
    have hS := WBand4.nonneg_S (a := x₁) (b := x₂) hw0 hw1
    have hww : 0 ≤ w * (1 - w) := mul_nonneg hw0 (sub_nonneg.2 hw1)
    -- A_w ≤ √(w x₁²+(1-w)x₂²) ≤ (w x₁⁴+(1-w) x₂⁴)^{1/4}
    have hA : w * x₁ + (1 - w) * x₂ ≤ Real.sqrt (w * x₁ ^ 2 + (1 - w) * x₂ ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_nonneg hww (sq_nonneg (x₁ - x₂))]
    have hQ : Real.sqrt (w * x₁ ^ 2 + (1 - w) * x₂ ^ 2) ≤ Real.sqrt (Real.sqrt (w * x₁ ^ 4 + (1 - w) * x₂ ^ 4)) := by
      apply Real.sqrt_le_sqrt
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_nonneg hww (sq_nonneg (x₁ ^ 2 - x₂ ^ 2))]
    have hA' : 1 - (w * x₁ + (1 - w) * x₂) ≤ Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_nonneg hww (sq_nonneg (x₁ - x₂))]
    linarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        1 - Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) ≤ f x₁ x₂ ∧
        f x₁ x₂ ≤ Real.sqrt (Real.sqrt (w * x₁ ^ 4 + (1 - w) * x₂ ^ 4))) →
      RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) ∧
    RegGen.{u} (fun x₁ x₂ => Real.sqrt (Real.sqrt (w * x₁ ^ 4 + (1 - w) * x₂ ^ 4)))
      = ((1 / 4 : ℝ) : EReal) :=
  RegGen_weighted_quartic_band_aux.{u} w hw0 hw1
