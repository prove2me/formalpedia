-- Prove2me | solution 1 for GoodHypotheses.Proper.fact_3_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:37:49.919149+00:00
-- url     : https://prove2.me/submissions/1b02bc25-32f3-48e8-9298-2e6a8d0bab0f

import Mathlib
import Definitions.hex_17.hex_e4.Def_GoodHypotheses_Proper_Densities

open MeasureTheory GoodHypotheses.Proper

theorem solution {X : Type*} [MeasurableSpace X] (μ : Measure X) (f g p S : X → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hp0 : ∀ x, 0 ≤ p x)
    (hf : Integrable f μ) (hg : Integrable g μ) (hp : Integrable p μ)
    (hS : IsScheffe f g S) (hSm : Measurable S) :
    ∫ x, f x * S x ∂μ - ∫ x, p x * S x ∂μ + ((∫ x, p x ∂μ) - ∫ x, f x ∂μ) / 2
      ≤ tvDist μ f p := by
  have hSb : ∀ᵐ x ∂μ, ‖S x‖ ≤ 1 := Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hS x).1], (hS x).2.1⟩
  have hfS : Integrable (fun x => f x * S x) μ :=
    hf.mul_bdd hSm.aestronglyMeasurable hSb
  have hpS : Integrable (fun x => p x * S x) μ :=
    hp.mul_bdd hSm.aestronglyMeasurable hSb
  have key : ∫ x, f x * S x ∂μ - ∫ x, p x * S x ∂μ + ((∫ x, p x ∂μ) - ∫ x, f x ∂μ) / 2
      = ∫ x, (f x - p x) * (S x - 1 / 2) ∂μ := by
    have h1 : (fun x => (f x - p x) * (S x - 1 / 2))
        = fun x => (f x * S x - p x * S x) + (1 / 2) * (p x - f x) := by
      funext x; ring
    have hA : Integrable (fun x => f x * S x - p x * S x) μ := hfS.sub hpS
    have hB : Integrable (fun x => (1 / 2 : ℝ) * (p x - f x)) μ := (hp.sub hf).const_mul _
    rw [h1, integral_add hA hB, integral_sub hfS hpS, integral_const_mul,
      integral_sub hp hf]
    ring
  have hSb' : ∀ᵐ x ∂μ, ‖S x - 1 / 2‖ ≤ 1 := Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hS x).1, (hS x).2.1]
  have hL : Integrable (fun x => (f x - p x) * (S x - 1 / 2)) μ :=
    (hf.sub hp).mul_bdd (c := 1) (hSm.sub measurable_const).aestronglyMeasurable hSb'
  rw [key, tvDist, ← integral_const_mul]
  refine integral_mono hL ((hf.sub hp).abs.const_mul _) fun x => ?_
  have h0 := (hS x).1
  have h1 := (hS x).2.1
  have habs : |S x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc (f x - p x) * (S x - 1 / 2) ≤ |(f x - p x) * (S x - 1 / 2)| := le_abs_self _
    _ = |f x - p x| * |S x - 1 / 2| := abs_mul _ _
    _ ≤ |f x - p x| * (1 / 2) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = 1 / 2 * |f x - p x| := mul_comm _ _
