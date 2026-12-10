-- Prove2me | solution 1 for Mata2024.Bridges.densityReverseClosedBand
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:35:00.3686+00:00
-- url     : https://prove2.me/submissions/c8ee2dbb-9d6a-4e74-8ade-7ad4040ac5ab

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (b : ℝ) (f d : ℝ→ℝ) (hD : DensityOn f d (Icc 0 b))
    (hC : ContinuousOn d (Icc 0 b)) :
    let F (x : ℝ) := f (b-x)
    let D (x : ℝ) := -d (b-x)
    DensityOn F D (Ioc 0 b) ∧ ContinuousOn D (Ioc 0 b) := by
  intro F D
  obtain ⟨hm, hL, hI⟩ := hD
  have hmap : ∀ x ∈ Ioc 0 b, b - x ∈ Icc 0 b := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact (hm.comp (measurable_const.sub measurable_id)).neg
  · intro x hx
    obtain ⟨ε, C, hε, h⟩ := hL (b - x) (hmap x hx)
    refine ⟨ε, C, hε, ?_⟩
    rintro y ⟨hy, hy1, hy2⟩
    have := h (b - y) ⟨hmap y hy, by linarith, by linarith⟩
    simpa [D] using this
  · intro x hx y hy hxy
    obtain ⟨h1, h2⟩ := hI (b - y) (hmap y hy) (b - x) (hmap x hx) (by linarith)
    have e : ∫ u in x..y, D u = ∫ u in x..y, -(d (b - u)) := rfl
    have h3 : IntervalIntegrable (fun u => d (b - u)) volume x y := by
      have := h1.comp_sub_left b
      simpa using this.symm
    refine ⟨h3.neg, ?_⟩
    rw [e, intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left (fun u => d u) b]
    simp only [F]
    linarith
  · refine (hC.comp (continuousOn_const.sub continuousOn_id) (fun x hx => hmap x hx)).neg
