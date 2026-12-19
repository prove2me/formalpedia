-- Prove2me | solution 1 for CVQKD.Discrete.transported_synthesis
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:59.071694+00:00
-- url     : https://prove2.me/submissions/7f0fa761-afac-444c-9e95-99af4f727b7f

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

section
/-! Weighted Bessel synthesis and disjoint coefficient errors. -/
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal InnerProductSpace
open scoped NNReal
namespace CVQKD.Discrete
variable {X Y H G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {μ : Measure X} {ν : Measure Y}

/-- Pull the Bessel estimate back using domination of the *weighted* pushforward. -/
private theorem pullback_square (F : X → Y) (j : X → ℝ≥0)
    (hF : Measurable F) (hj : Measurable j)
    (hpush : (μ.withDensity fun x => (j x : ℝ≥0∞)).map F ≤ ν)
    (f : Y → ℝ) (hf : Integrable f ν) (hn : ∀ y, 0 ≤ f y) :
    Integrable (fun x => (j x : ℝ) * f (F x)) μ ∧
    ∫ x, (j x : ℝ) * f (F x) ∂μ ≤ ∫ y, f y ∂ν := by
  have hi := hf.mono_measure hpush
  have hc := (integrable_map_measure hi.aestronglyMeasurable hF.aemeasurable).mp hi
  refine ⟨(integrable_withDensity_iff_integrable_coe_smul hj).mp hc, ?_⟩
  have h := integral_mono_measure hpush (Filter.Eventually.of_forall hn) hf
  rw [integral_map hF.aemeasurable hi.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul hj] at h
  exact h

private theorem twice_le_of_sq_le_mul {r a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : r ^ 2 ≤ a * b) : 2 * r ≤ a + b := by
  by_contra! h
  have ht := pow_lt_pow_left₀ h (add_nonneg ha hb) (by decide : (2 : ℕ) ≠ 0)
  nlinarith only [ht, hr, sq_nonneg (a-b)]
end CVQKD.Discrete
end

/-! Weighted Bessel synthesis and disjoint coefficient errors. -/
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal InnerProductSpace
open scoped NNReal
open CVQKD
open CVQKD.Discrete
variable {X Y H G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {μ : Measure X} {ν : Measure Y}

theorem solution (F : X → Y) (j : X → ℝ≥0)
    (hF : Measurable F) (hj : Measurable j)
    (hpush : (μ.withDensity fun x => (j x : ℝ≥0∞)).map F ≤ ν)
    (φ : Y → G)
    (hframe : ∀ v : G, Integrable (fun y => ‖⟪v,φ y⟫_ℂ‖ ^ 2) ν ∧
        ∫ y, ‖⟪v,φ y⟫_ℂ‖ ^ 2 ∂ν ≤ ‖v‖ ^ 2)
    (c : X → ℂ) (hc : Integrable (fun x => c x • φ (F x)) μ)
    (g : X → ℝ) (hg : Integrable g μ)
    (hcost : ∀ᵐ x ∂μ, 0 ≤ g x ∧ ‖c x‖ ^ 2 ≤ g x * (j x : ℝ)) :
    ‖∫ x, c x • φ (F x) ∂μ‖ ^ 2 ≤ ∫ x, g x ∂μ := by
  let v := ∫ x, c x • φ (F x) ∂μ
  let f := fun y => ‖⟪v,φ y⟫_ℂ‖ ^ 2
  obtain ⟨hi, hB⟩ := pullback_square F j hF hj hpush f (hframe v).1 (fun _ => sq_nonneg _)
  let r := fun x => ‖⟪v, c x • φ (F x)⟫_ℂ‖
  have hr : Integrable r μ := (Integrable.const_inner (𝕜 := ℂ) v hc).norm
  have hv : ‖v‖ ^ 2 ≤ ∫ x, r x ∂μ := by
    calc
      _ = ‖⟪v,v⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K, norm_pow]; simp
      _ = ‖∫ x, ⟪v, c x • φ (F x)⟫_ℂ ∂μ‖ := by rw [integral_inner hc]
      _ ≤ _ := norm_integral_le_integral_norm _
  have hm : (fun x => 2 * r x) ≤ᵐ[μ] fun x => g x + (j x : ℝ) * f (F x) := by
    filter_upwards [hcost] with x hx
    refine twice_le_of_sq_le_mul hx.1 (mul_nonneg (j x).coe_nonneg (sq_nonneg _)) ?_
    dsimp only [r, f]
    rw [inner_smul_right, norm_mul, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
  have he := integral_mono_ae (hr.const_mul 2) (hg.add hi) hm
  simp only [Pi.add_apply, integral_const_mul, integral_add hg hi] at he
  change ‖v‖ ^ 2 ≤ _
  linarith only [he, hv, hB.trans (hframe v).2]
