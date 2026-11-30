-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertCappedMomentMonotoneRatios
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:12:54.882828+00:00
-- url     : https://prove2.me/submissions/1565e445-7357-4a6a-8064-692e87033de0

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

/-- Capped moments are increasing, and their reciprocally normalised ratios are increasing. -/
theorem solution (mu : Measure Real) :
    MonotoneOn (fun x : Real => ∫⁻ u in Ioi (0 : Real),
      ENNReal.ofReal (min x u) ∂mu) (Ioi 0) ∧
    MonotoneOn (fun x : Real => ENNReal.ofReal x /
      (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu)) (Ioi 0) := by
  let A (x : Real) := ∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu
  have hn (x y : Real) (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
      A y / ENNReal.ofReal y ≤ A x / ENNReal.ofReal x := by
    simp only [A, div_eq_mul_inv]
    rw [← lintegral_mul_const _ (by fun_prop : Measurable (fun u : Real =>
      ENNReal.ofReal (min y u))), ← lintegral_mul_const _ (by fun_prop : Measurable (fun u : Real =>
      ENNReal.ofReal (min x u)))]
    apply lintegral_mono
    intro u
    dsimp only
    by_cases hu : 0 ≤ u
    · rw [← div_eq_mul_inv, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hy,
        ← ENNReal.ofReal_div_of_pos hx]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_div_iff₀ hy hx).2
      rcases le_total u x with h|h
      · rw [min_eq_right h, min_eq_right (h.trans hxy)]
        exact mul_le_mul_of_nonneg_left hxy hu
      · rw [min_eq_left h]
        simpa only [mul_comm y x] using mul_le_mul_of_nonneg_right (min_le_left y u) hx.le
    · have hux : u ≤ x := (le_of_not_ge hu).trans hx.le
      have huy : u ≤ y := hux.trans hxy
      simp [min_eq_right hux,min_eq_right huy,ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hu)]
  refine ⟨?_,?_⟩
  · intro x hx y hy hxy
    exact lintegral_mono (fun u => ENNReal.ofReal_le_ofReal (min_le_min_right u hxy))
  · intro x hx y hy hxy
    change 0 < x at hx
    change 0 < y at hy
    change ENNReal.ofReal x / A x ≤ ENNReal.ofReal y / A y
    have hx0 := ne_of_gt (ENNReal.ofReal_pos.mpr hx)
    have hy0 := ne_of_gt (ENNReal.ofReal_pos.mpr hy)
    have h := ENNReal.inv_le_inv.mpr (hn x y hx hy hxy)
    simpa only [ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl hx0),
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inl hy0)] using h
