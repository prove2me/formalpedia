-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.independent_splice_compensator_average_matches_mean_compensator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:25:40.276426+00:00
-- url     : https://prove2.me/submissions/52d61086-596b-48f1-979f-c708bfd67709

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
set_option autoImplicit false

theorem solution {ξ : Type} [MeasurableSpace ξ] (Q : Measure ξ) [IsFiniteMeasure Q]
    (D : ℝ × ξ → ℝ) (a ψ : ℝ) (ha : 0 ≤ a)
    (hA : Integrable (fun z => D (a,z)) Q)
    (hJ : Integrable D ((volume.restrict (Ioc 0 a)).prod Q)) :
    let G (t : ℝ) := ∫ z, D (t,z) ∂Q
    (∫ z, D (a,z) - ψ * (∫ t in (0:ℝ)..a, D (t,z)) ∂Q) =
      G a - ψ * (∫ t in (0:ℝ)..a, G t) := by
  let I := volume.restrict (Ioc (0:ℝ) a)
  letI : IsFiniteMeasure I := ⟨by
    simpa [I] using (measure_Ioc_lt_top (μ := volume) (a := (0:ℝ)) (b := a))⟩
  have hI : Integrable (fun z => ∫ t in (0:ℝ)..a, D (t,z)) Q := by
    simpa only [intervalIntegral.integral_of_le ha] using
      hJ.integral_prod_right (μ := I) (ν := Q)
  dsimp only
  rw [integral_sub hA (hI.const_mul ψ),integral_const_mul]
  simp only [intervalIntegral.integral_of_le ha]
  rw [integral_integral_swap (μ := Q) (ν := I) (f := fun z t => D (t,z))]
  exact hJ.swap
