-- Prove2me | solution 1 for PriorAgnosticAgg.Reg01_one_sided_bands
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:26:06.242208+00:00
-- url     : https://prove2.me/submissions/652e769a-9153-49c1-9faa-30f66bc1cfda

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag
import Theorems.hex_ab.hex_1e.Thm_PriorAgnosticAgg_RegGen_one_sided_quadratic_band
import Theorems.hex_b3.hex_43.Thm_PriorAgnosticAgg_RegGen_one_sided_quadratic_band_lower
import Theorems.hex_84.hex_15.Thm_PriorAgnosticAgg_RegGen_weighted_exp_mean
import Theorems.hex_cc.hex_41.Thm_PriorAgnosticAgg_RegGen_boundary_test

universe u
namespace PriorAgnosticAgg

namespace R01OS

lemma reg01_le_gen (f : ℝ → ℝ → ℝ) :
    Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ RegGen.{u} f := by
  unfold RegGen Reg
  exact iSup_mono fun I => iSup_le fun _ => le_iSup (fun _ : True => ((regret f I : ℝ) : EReal)) trivial

lemma reg01_ge (f : ℝ → ℝ → ℝ) :
    ((1 / 4 : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by
  refine le_trans ?_ (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).1
  rw [EReal.coe_le_coe_iff]
  nlinarith [sq_nonneg (f (1 / 2) (1 / 2) - 1 / 2)]

lemma of_gen (f : ℝ → ℝ → ℝ) (h : RegGen.{u} f = ((1 / 4 : ℝ) : EReal)) :
    Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) :=
  le_antisymm ((reg01_le_gen.{u} f).trans h.le) (reg01_ge.{u} f)

end R01OS

/-- **Known states `{0,1}`: one-sided quadratic bands, the clipped threshold, and weighted
exponential means.** -/
theorem Reg01_one_sided_bands_aux :
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        (x₁ + x₂) / 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2 + 31 / 50 * (x₁ - x₂) ^ 2 ∧ f x₁ x₂ ≤ 1) →
      Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        0 ≤ f x₁ x₂ ∧ (x₁ + x₂) / 2 - 31 / 50 * (x₁ - x₂) ^ 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2) →
      Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ κ : ℝ, 63 / 100 ≤ κ →
      ((1 / 4 : ℝ) : EReal) < Reg.{u} (fun x₁ x₂ => min 1 ((x₁ + x₂) / 2 + κ * (x₁ - x₂) ^ 2))
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)) ∧
    (∀ w k : ℝ, 0 ≤ w → w ≤ 1 → k ≠ 0 → |k| ≤ 3 →
      Reg.{u} (fun x₁ x₂ => Real.log (w * Real.exp (k * x₁) + (1 - w) * Real.exp (k * x₂)) / k)
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) := by
  refine ⟨fun f hfm hb => R01OS.of_gen.{u} f (RegGen_one_sided_quadratic_band.{u} f hfm hb),
    fun f hfm hb => R01OS.of_gen.{u} f (RegGen_one_sided_quadratic_band_lower.{u} f hfm hb), ?_,
    fun w k hw0 hw1 hk0 hk => R01OS.of_gen.{u} _ (RegGen_weighted_exp_mean.{u} w k hw0 hw1 hk0 hk)⟩
  intro κ hκ
  have h := (RegGen_boundary_test.{u} (fun x₁ x₂ => min 1 ((x₁ + x₂) / 2 + κ * (x₁ - x₂) ^ 2)) (3 / 4)
    (by norm_num) (by norm_num)).1
  refine lt_of_lt_of_le ?_ h
  rw [EReal.coe_lt_coe_iff]
  have hF1 : 0.729375 ≤ min 1 ((0 + 3 / 4) / 2 + κ * (0 - 3 / 4) ^ 2) :=
    le_min (by norm_num) (by norm_num; linarith)
  have hF2 : 0.729375 ≤ min 1 ((3 / 4 + 0) / 2 + κ * (3 / 4 - 0) ^ 2) :=
    le_min (by norm_num) (by norm_num; linarith)
  have hD : min 1 ((3 / 4 + 3 / 4) / 2 + κ * (3 / 4 - 3 / 4) ^ 2) = (3 / 4 : ℝ) := by norm_num
  rw [hD]
  set F1 := min 1 ((0 + 3 / 4) / 2 + κ * (0 - 3 / 4) ^ 2)
  set F2 := min 1 ((3 / 4 + 0) / 2 + κ * (3 / 4 - 0) ^ 2)
  norm_num at hF1 hF2 ⊢
  nlinarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        (x₁ + x₂) / 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2 + 31 / 50 * (x₁ - x₂) ^ 2 ∧ f x₁ x₂ ≤ 1) →
      Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ f : ℝ → ℝ → ℝ, Measurable (Function.uncurry f) →
      (∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1,
        0 ≤ f x₁ x₂ ∧ (x₁ + x₂) / 2 - 31 / 50 * (x₁ - x₂) ^ 2 ≤ f x₁ x₂ ∧ f x₁ x₂ ≤ (x₁ + x₂) / 2) →
      Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ κ : ℝ, 63 / 100 ≤ κ →
      ((1 / 4 : ℝ) : EReal) < Reg.{u} (fun x₁ x₂ => min 1 ((x₁ + x₂) / 2 + κ * (x₁ - x₂) ^ 2))
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)) ∧
    (∀ w k : ℝ, 0 ≤ w → w ≤ 1 → k ≠ 0 → |k| ≤ 3 →
      Reg.{u} (fun x₁ x₂ => Real.log (w * Real.exp (k * x₁) + (1 - w) * Real.exp (k * x₂)) / k)
        (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal)) :=
  Reg01_one_sided_bands_aux.{u}
