-- Prove2me | solution 1 for Kyprianou.Ch05.densityRatioIntegralLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:00:48.124534+00:00
-- url     : https://prove2.me/submissions/8d48ca6a-b41c-485c-9b67-b160d2b33eb7

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Dominated convergence on the unit interval, then integrate a power. -/
theorem solution
    (u : Real → Real) (rho : Real) (l : Filter Real) [l.IsCountablyGenerated]
    (hu : Measurable u) (hrho : 0 < rho)
    (hRatio : ∀ y : Real, 0 < y → y ≤ 1 →
      Tendsto (fun x => u (x*y)/u x) l (nhds (y^(rho-1))))
    (B : Real → Real) (hB : IntegrableOn B (Ioc 0 1))
    (hBound : ∀ᶠ x in l, ∀ᵐ y ∂volume.restrict (Ioc 0 1),
      ‖u (x*y)/u x‖ ≤ B y) :
    Tendsto (fun x => ∫ y in Ioc (0 : Real) 1,
      u (x*y)/u x) l (nhds (1/rho)) := by
  have hm : ∀ᶠ x in l, AEStronglyMeasurable
      (fun y => u (x*y)/u x) (volume.restrict (Ioc 0 1)) :=
    Eventually.of_forall fun x =>
      ((hu.comp (measurable_const.mul measurable_id)).div_const (u x)).aestronglyMeasurable
  have hl : ∀ᵐ y : Real ∂volume.restrict (Ioc 0 1),
      Tendsto (fun x => u (x*y)/u x) l (nhds (y^(rho-1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hRatio y hy.1 hy.2
  have h := tendsto_integral_filter_of_dominated_convergence B hm hBound hB hl
  have he : (∫ y in Ioc (0 : Real) 1, y^(rho-1)) = 1/rho := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:Real) ≤ 1)]
    rw [integral_rpow (Or.inl (by linarith : -1 < rho-1)),sub_add_cancel,
      Real.one_rpow,Real.zero_rpow hrho.ne',sub_zero]
  rwa [he] at h
