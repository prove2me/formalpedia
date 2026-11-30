-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertReflectedNegativeCappedMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:28:06.306391+00:00
-- url     : https://prove2.me/submissions/5c8f9aad-25c6-4c08-ae9e-cd31a2b2c455

import Theorems.hex_f6.hex_f4.Thm_Kyprianou_Ch06_WorkerA_bertIntegratedTailCappedMoment
import Mathlib.MeasureTheory.Measure.Restrict
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Bertoin's original negative tail denominator equals the reflected capped moment. -/
theorem solution (nu : Measure Real) [SFinite nu] (x : Real) :
    (∫⁻ y in Ioo (0 : Real) x, nu (Iio (-y)) ∂volume) =
      ∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u)
        ∂((nu.restrict (Iio (0 : Real))).map (fun z : Real => -z)) := by
  let mu := (nu.restrict (Iio (0 : Real))).map (fun z : Real => -z)
  have he : (∫⁻ y in Ioo (0 : Real) x, nu (Iio (-y)) ∂volume) =
      ∫⁻ y in Ioo (0 : Real) x, mu (Ioi y) ∂volume := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro y hy
    change nu (Iio (-y)) = mu (Ioi y)
    have hp : (fun z : Real => -z) ⁻¹' Ioi y = Iio (-y) := by
      ext z
      simp
    rw [show mu = (nu.restrict (Iio (0 : Real))).map (fun z : Real => -z) from rfl,
      Measure.map_apply measurable_neg measurableSet_Ioi,hp,
      Measure.restrict_apply measurableSet_Iio,
      inter_eq_left.mpr (show Iio (-y) ⊆ Iio (0 : Real) from
        fun z hz => hz.trans (neg_neg_of_pos hy.1))]
  exact he.trans (Kyprianou.Ch06.WorkerA.bertIntegratedTailCappedMoment mu x)
