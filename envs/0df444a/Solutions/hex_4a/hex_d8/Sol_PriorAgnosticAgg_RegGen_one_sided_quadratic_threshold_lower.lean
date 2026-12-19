-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_one_sided_quadratic_threshold_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:24:34.752607+00:00
-- url     : https://prove2.me/submissions/892e8f24-173e-4a92-8b6f-c87fba350877

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_43.hex_2d.Def_PriorAgnosticAgg_SymInst
import Theorems.hex_ab.hex_1e.Thm_PriorAgnosticAgg_RegGen_one_sided_quadratic_band
import Theorems.hex_cc.hex_41.Thm_PriorAgnosticAgg_RegGen_boundary_test
import Theorems.hex_b0.hex_31.Thm_PriorAgnosticAgg_Reg_relabel_eq

universe u

namespace PriorAgnosticAgg

/-- **One-sided quadratic band below the arithmetic mean.** Every measurable aggregator with
`max(0, A - (31/50)(x₁ - x₂)²) ≤ f ≤ A` on `[0,1]²` is general-minimax. -/
theorem RegGen_one_sided_quadratic_band_lower_aux (f : ℝ → ℝ → ℝ) (hfm : Measurable (Function.uncurry f))
    (hband : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      0 ≤ f x₁ x₂ ∧ (x₁ + x₂) / 2 - 31 / 50 * (x₁ - x₂) ^ 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
  set g : ℝ → ℝ → ℝ := fun x₁ x₂ => 1 - f (1 - x₁) (1 - x₂) with hg
  have hgm : Measurable (Function.uncurry g) := by
    have : Function.uncurry g = (fun p : ℝ × ℝ => 1 - Function.uncurry f (1 - p.1, 1 - p.2)) := by
      funext p; rfl
    rw [this]
    exact measurable_const.sub (hfm.comp (by fun_prop))
  have hgb : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
      (x₁ + x₂) / 2 ≤ g x₁ x₂ ∧ g x₁ x₂ ≤ (x₁ + x₂) / 2 + 31 / 50 * (x₁ - x₂) ^ 2 ∧ g x₁ x₂ ≤ 1 := by
    intro x₁ h₁ x₂ h₂
    have m₁ : 1 - x₁ ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [h₁.2], by linarith [h₁.1]⟩
    have m₂ : 1 - x₂ ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [h₂.2], by linarith [h₂.1]⟩
    obtain ⟨p, l, r⟩ := hband _ m₁ _ m₂
    have e : ((1 - x₁) - (1 - x₂)) ^ 2 = (x₁ - x₂) ^ 2 := by ring
    rw [e] at l
    simp only [hg]
    refine ⟨by linarith, by linarith, by linarith⟩
  have h1 := RegGen_one_sided_quadratic_band.{u} g hgm hgb
  have h2 := (Reg_relabel_eq.{u} f (fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)).2
  unfold RegGen at h1 ⊢
  rw [← h2]; exact h1

/-- **Near-sharp threshold, mirrored.** `max(0, A - κ(x₁ - x₂)²)` is general-minimax for
`0 ≤ κ ≤ 31/50` and not for `κ ≥ 63/100`. -/
theorem RegGen_one_sided_quadratic_threshold_lower_aux (κ : ℝ) (hκ0 : 0 ≤ κ) :
    (κ ≤ 31 / 50 →
      RegGen.{u} (fun x₁ x₂ => max 0 ((x₁ + x₂) / 2 - κ * (x₁ - x₂) ^ 2)) = ((1 / 4 : ℝ) : EReal)) ∧
    (63 / 100 ≤ κ →
      ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => max 0 ((x₁ + x₂) / 2 - κ * (x₁ - x₂) ^ 2))) := by
  constructor
  · intro hκ
    refine RegGen_one_sided_quadratic_band_lower_aux.{u} _ (by fun_prop) ?_
    intro a ha b hb
    have hA0 : 0 ≤ (a + b) / 2 := by linarith [ha.1, hb.1]
    have hd : 0 ≤ (a - b) ^ 2 := sq_nonneg _
    refine ⟨le_max_left _ _, le_trans (by nlinarith) (le_max_right _ _), max_le hA0 (by nlinarith)⟩
  · intro hκ
    have h := (RegGen_boundary_test.{u} (fun x₁ x₂ => max 0 ((x₁ + x₂) / 2 - κ * (x₁ - x₂) ^ 2)) (3 / 4)
      (by norm_num) (by norm_num)).2.2.2
    refine lt_of_lt_of_le ?_ h
    rw [EReal.coe_lt_coe_iff]
    have hF1 : 0.729375 ≤ 1 - max 0 ((1 + (1 - 3 / 4)) / 2 - κ * (1 - (1 - 3 / 4)) ^ 2) := by
      have : max 0 ((1 + (1 - 3 / 4)) / 2 - κ * (1 - (1 - 3 / 4)) ^ 2) ≤ 0.270625 :=
        max_le (by norm_num) (by norm_num; linarith)
      linarith
    have hF2 : 0.729375 ≤ 1 - max 0 (((1 - 3 / 4) + 1) / 2 - κ * ((1 - 3 / 4) - 1) ^ 2) := by
      have : max 0 (((1 - 3 / 4) + 1) / 2 - κ * ((1 - 3 / 4) - 1) ^ 2) ≤ 0.270625 :=
        max_le (by norm_num) (by norm_num; linarith)
      linarith
    have hD : max 0 (((1 - 3 / 4) + (1 - 3 / 4)) / 2 - κ * ((1 - 3 / 4) - (1 - 3 / 4)) ^ 2) = (1 / 4 : ℝ) := by
      norm_num
    rw [hD]
    set F1 := 1 - max 0 ((1 + (1 - 3 / 4)) / 2 - κ * (1 - (1 - 3 / 4)) ^ 2) with hF1d
    set F2 := 1 - max 0 (((1 - 3 / 4) + 1) / 2 - κ * ((1 - 3 / 4) - 1) ^ 2) with hF2d
    have e1 : (1 - max 0 ((1 + (1 - 3 / 4)) / 2 - κ * (1 - (1 - 3 / 4)) ^ 2)) = F1 := rfl
    norm_num at hF1 hF2 ⊢
    nlinarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (κ : ℝ) (hκ0 : 0 ≤ κ) :
    (κ ≤ 31 / 50 →
      RegGen.{u} (fun x₁ x₂ => max 0 ((x₁ + x₂) / 2 - κ * (x₁ - x₂) ^ 2)) = ((1 / 4 : ℝ) : EReal)) ∧
    (63 / 100 ≤ κ →
      ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => max 0 ((x₁ + x₂) / 2 - κ * (x₁ - x₂) ^ 2))) :=
  RegGen_one_sided_quadratic_threshold_lower_aux.{u} κ hκ0
