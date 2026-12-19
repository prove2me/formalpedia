-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_weighted_multiplier_criterion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:48:33.10201+00:00
-- url     : https://prove2.me/submissions/ad944b56-1087-409f-bb6c-649e08fe0695

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_5e.hex_71.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate_two
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u

namespace PriorAgnosticAgg

/-- **Weight-free multiplier criterion for weighted-average profiles.** Let `w ∈ [0,1]`,
`h : [0,1] → [0,1]` measurable and `m` a bounded measurable multiplier such that
`x ↦ -x m(x)` and `x ↦ (1-x) m(x)` are convex on `[0,1]`, and on the diagonal
`h(x)^2 ≤ 1/4 - 2x m(x)`, `(1-h(x))^2 ≤ 1/4 + 2(1-x) m(x)`. Then
`f(x₁,x₂) = h(w x₁ + (1-w) x₂)` is general-minimax. -/
theorem RegGen_weighted_multiplier_criterion_aux (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (h m : ℝ → ℝ) (C : ℝ) (hm : Measurable h) (hmm : Measurable m)
    (hC : ∀ x ∈ Set.Icc (0:ℝ) 1, |m x| ≤ C)
    (h01 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ h x ∧ h x ≤ 1)
    (hG : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => -(x * m x)))
    (hH : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => (1 - x) * m x))
    (hd0 : ∀ x ∈ Set.Icc (0:ℝ) 1, h x ^ 2 ≤ 1 / 4 - 2 * x * m x)
    (hd1 : ∀ x ∈ Set.Icc (0:ℝ) 1, (1 - h x) ^ 2 ≤ 1 / 4 + 2 * (1 - x) * m x) :
    RegGen.{u} (fun x₁ x₂ => h (w * x₁ + (1 - w) * x₂)) = ((1 / 4 : ℝ) : EReal) := by
  set f : ℝ → ℝ → ℝ := fun x₁ x₂ => h (w * x₁ + (1 - w) * x₂) with hf
  have hmid : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
      w * a + (1 - w) * b ∈ Set.Icc (0:ℝ) 1 := by
    intro a ha b hb
    refine ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩
  have hagg : IsAggFn f := fun a ha b hb =>
    ⟨(h01 _ (hmid a ha b hb)).1, (h01 _ (hmid a ha b hb)).2⟩
  have hfm : Measurable (Function.uncurry f) := by
    rw [hf]; unfold Function.uncurry
    exact hm.comp (by fun_prop)
  have hm2 : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC _ hm2)
  refine le_antisymm (RegGen_multiplier_certificate_two.{u} f (fun x => 2 * w * m x)
    (fun x => 2 * (1 - w) * m x) (2 * C) (1 / 4) hagg hfm (by fun_prop) (by fun_prop) ?_ ?_ ?_) ?_
  · intro x hx
    have := hC x hx
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * w)]
    nlinarith [abs_nonneg (m x)]
  · intro x hx
    have := hC x hx
    rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * (1 - w))]
    nlinarith [abs_nonneg (m x)]
  · intro a ha b hb
    have hA := hmid a ha b hb
    have e0 := hd0 _ hA
    have e1 := hd1 _ hA
    have c0 := hG.2 ha hb hw0 (by linarith : (0:ℝ) ≤ 1 - w) (by ring : w + (1 - w) = 1)
    have c1 := hH.2 ha hb hw0 (by linarith : (0:ℝ) ≤ 1 - w) (by ring : w + (1 - w) = 1)
    simp only [smul_eq_mul] at c0 c1
    show h (w * a + (1 - w) * b) ^ 2 ≤ _ ∧ (1 - h (w * a + (1 - w) * b)) ^ 2 ≤ _
    constructor <;> nlinarith
  · have e0 := hd0 _ hm2
    have e1 := hd1 _ hm2
    have e : f (1 / 2) (1 / 2) = 1 / 2 := by
      rw [hf]; simp only []
      rw [show w * (1 / 2) + (1 - w) * (1 / 2) = (1 / 2 : ℝ) by ring]
      nlinarith [sq_nonneg (h (1 / 2) - 1 / 2)]
    have hd := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) hd
    rw [e]; norm_num

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (h m : ℝ → ℝ) (C : ℝ) (hm : Measurable h) (hmm : Measurable m)
    (hC : ∀ x ∈ Set.Icc (0:ℝ) 1, |m x| ≤ C)
    (h01 : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ h x ∧ h x ≤ 1)
    (hG : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => -(x * m x)))
    (hH : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun x => (1 - x) * m x))
    (hd0 : ∀ x ∈ Set.Icc (0:ℝ) 1, h x ^ 2 ≤ 1 / 4 - 2 * x * m x)
    (hd1 : ∀ x ∈ Set.Icc (0:ℝ) 1, (1 - h x) ^ 2 ≤ 1 / 4 + 2 * (1 - x) * m x) :
    RegGen.{u} (fun x₁ x₂ => h (w * x₁ + (1 - w) * x₂)) = ((1 / 4 : ℝ) : EReal) :=
  RegGen_weighted_multiplier_criterion_aux.{u} w hw0 hw1 h m C hm hmm hC h01 hG hH hd0 hd1
