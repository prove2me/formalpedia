-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_weighted_quasi_arith_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:54:03.580072+00:00
-- url     : https://prove2.me/submissions/c11d972d-e044-4cea-af65-4f50ca0bfbe7

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_b4.hex_32.Thm_PriorAgnosticAgg_RegGen_weighted_quartic_band

universe u

namespace PriorAgnosticAgg

namespace WQA

lemma pow_rpow_quarter {a : ℝ} (ha : 0 ≤ a) : (a ^ 4) ^ (1 / 4 : ℝ) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

end WQA

/-- **Weighted quasi-arithmetic means.** Let `g` be strictly increasing and convex on `[0,1]`, with
`s ↦ g(s^{1/4})` concave on `[0,1]`. Any measurable `f` with values in `[0,1]` solving
`g(f(x₁,x₂)) = w g(x₁) + (1-w) g(x₂)` on `[0,1]²` is general-minimax. -/
theorem RegGen_weighted_quasi_arith_mean_aux (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (g : ℝ → ℝ)
    (hg : StrictMonoOn g (Set.Icc (0:ℝ) 1)) (hcv : ConvexOn ℝ (Set.Icc (0:ℝ) 1) g)
    (hcc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (fun s => g (s ^ (1 / 4 : ℝ))))
    (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hf01 : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1, f x₁ x₂ ∈ Set.Icc (0:ℝ) 1)
    (hfg : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1, g (f x₁ x₂) = w * g x₁ + (1 - w) * g x₂) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
  refine (RegGen_weighted_quartic_band.{u} w hw0 hw1).1 f hfm ?_
  intro x₁ h₁ x₂ h₂
  have hF := hf01 x₁ h₁ x₂ h₂
  have hG := hfg x₁ h₁ x₂ h₂
  obtain ⟨a0, a1⟩ := h₁; obtain ⟨b0, b1⟩ := h₂
  have hw1' : 0 ≤ 1 - w := sub_nonneg.2 hw1
  constructor
  · -- lower: 1 - Q_w(1-x) ≤ A_w ≤ f
    set A := w * x₁ + (1 - w) * x₂ with hA
    have hA0 : 0 ≤ A := by have := mul_nonneg hw0 a0; have := mul_nonneg hw1' b0; linarith
    have hA1 : A ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left a1 hw0, mul_le_mul_of_nonneg_left b1 hw1']
    have hJ := hcv.2 ⟨a0, a1⟩ ⟨b0, b1⟩ hw0 hw1' (by ring)
    simp only [smul_eq_mul] at hJ
    have hAf : A ≤ f x₁ x₂ := (hg.le_iff_le ⟨hA0, hA1⟩ hF).1 (by rw [hG]; exact hJ)
    have hww : 0 ≤ w * (1 - w) := mul_nonneg hw0 hw1'
    have hA' : 1 - A ≤ Real.sqrt (w * (1 - x₁) ^ 2 + (1 - w) * (1 - x₂) ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_nonneg hww (sq_nonneg (x₁ - x₂))]
    linarith
  · -- upper: f ≤ M_{4,w}
    have ma : x₁ ^ 4 ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, pow_le_one₀ a0 a1⟩
    have mb : x₂ ^ 4 ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity, pow_le_one₀ b0 b1⟩
    have hc := hcc.2 ma mb hw0 hw1' (by ring)
    simp only [smul_eq_mul, WQA.pow_rpow_quarter a0, WQA.pow_rpow_quarter b0] at hc
    set Z := w * x₁ ^ 4 + (1 - w) * x₂ ^ 4 with hZ
    have Z0 : 0 ≤ Z := by
      have := mul_nonneg hw0 ma.1; have := mul_nonneg hw1' mb.1; linarith
    have Z1 : Z ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left ma.2 hw0, mul_le_mul_of_nonneg_left mb.2 hw1']
    have hsqrt : Real.sqrt (Real.sqrt Z) = Z ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Z0]; norm_num
    have hU : Z ^ (1 / 4 : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨Real.rpow_nonneg Z0 _, Real.rpow_le_one Z0 Z1 (by norm_num)⟩
    rw [hsqrt]
    exact (hg.le_iff_le hF hU).1 (by rw [hG]; exact hc)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (g : ℝ → ℝ)
    (hg : StrictMonoOn g (Set.Icc (0:ℝ) 1)) (hcv : ConvexOn ℝ (Set.Icc (0:ℝ) 1) g)
    (hcc : ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (fun s => g (s ^ (1 / 4 : ℝ))))
    (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hf01 : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1, f x₁ x₂ ∈ Set.Icc (0:ℝ) 1)
    (hfg : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1, g (f x₁ x₂) = w * g x₁ + (1 - w) * g x₂) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) :=
  RegGen_weighted_quasi_arith_mean_aux.{u} w hw0 hw1 g hg hcv hcc f hfm hf01 hfg
