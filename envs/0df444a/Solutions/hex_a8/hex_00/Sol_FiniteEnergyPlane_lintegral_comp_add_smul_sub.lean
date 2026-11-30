-- Prove2me | solution 1 for FiniteEnergyPlane.lintegral_comp_add_smul_sub
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T20:24:47.487128+00:00
-- url     : https://prove2.me/submissions/8fcf359d-43f4-48fa-88ef-48937fc78399

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

/-- Lebesgue integrals over `ℂ` under the homothety `z ↦ x + t (z - x)`, `t > 0`. -/
theorem rk1b_main (H : ℂ → ℝ≥0∞) (hH : Measurable H) (x : ℂ) {t : ℝ} (ht : 0 < t) :
    ∫⁻ z, H (x + t • (z - x)) = ENNReal.ofReal (t ^ 2)⁻¹ * ∫⁻ z, H z := by
  have he : ∀ z : ℂ, x + t • (z - x) = t • z + (x - t • x) := fun z => by
    rw [smul_sub]; abel
  simp_rw [he]
  have hF : Measurable fun w : ℂ => H (w + (x - t • x)) := hH.comp (measurable_add_const _)
  have hmap := Measure.map_addHaar_smul (volume : Measure ℂ) ht.ne'
  rw [← lintegral_map hF (measurable_const_smul t), hmap, lintegral_smul_measure,
    lintegral_add_right_eq_self (fun w => H w) (x - t • x), Complex.finrank_real_complex,
    abs_of_pos (by positivity), smul_eq_mul]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : ℂ → ℝ≥0∞) (hH : Measurable H) (x : ℂ) {t : ℝ}
    (ht : 0 < t) :
    ∫⁻ z, H (x + t • (z - x)) = ENNReal.ofReal (t ^ 2)⁻¹ * ∫⁻ z, H z :=
  rk1b_main H hH x ht
