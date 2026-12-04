-- Prove2me | solution 1 for GoodHypotheses.Proper.fact_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:37:25.65425+00:00
-- url     : https://prove2.me/submissions/5d8a9e69-636e-4068-b8bb-6edbeee4311e

import Mathlib
import Definitions.hex_17.hex_e4.Def_GoodHypotheses_Proper_Densities

open MeasureTheory GoodHypotheses.Proper

theorem solution {X : Type*} [MeasurableSpace X] (μ : Measure X) (f g S : X → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hf : Integrable f μ) (hg : Integrable g μ)
    (hS : IsScheffe f g S) (hSm : Measurable S) :
    tvDist μ f g = ∫ x, f x * S x ∂μ - ∫ x, g x * S x ∂μ
      + ((∫ x, g x ∂μ) - ∫ x, f x ∂μ) / 2 := by
  have hpt : ∀ x, |f x - g x| = 2 * (f x * S x) - 2 * (g x * S x) + (g x - f x) := by
    intro x
    obtain ⟨h0, h1, hgt, hlt⟩ := hS x
    rcases lt_trichotomy (g x) (f x) with h | h | h
    · rw [hgt h, abs_of_pos (by linarith)]; ring
    · rw [h]; simp
    · rw [hlt h, abs_of_neg (by linarith)]; ring
  have hSb : ∀ᵐ x ∂μ, ‖S x‖ ≤ 1 := Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hS x).1]; exact (hS x).2.1
  have hfS : Integrable (fun x => f x * S x) μ :=
    hf.mul_bdd hSm.aestronglyMeasurable hSb
  have hgS : Integrable (fun x => g x * S x) μ :=
    hg.mul_bdd hSm.aestronglyMeasurable hSb
  unfold tvDist
  simp_rw [hpt]
  have h2f : Integrable (fun x => 2 * (f x * S x)) μ := hfS.const_mul 2
  have h2g : Integrable (fun x => 2 * (g x * S x)) μ := hgS.const_mul 2
  have hgf : Integrable (fun x => g x - f x) μ := hg.sub hf
  have hd : Integrable (fun x => 2 * (f x * S x) - 2 * (g x * S x)) μ := h2f.sub h2g
  rw [integral_add hd hgf, integral_sub h2f h2g, integral_sub hg hf,
    integral_const_mul, integral_const_mul]
  ring
