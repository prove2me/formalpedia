-- Prove2me | solution 1 for Kyprianou.Ch05.boundedJumpKernelIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:36:34.866353+00:00
-- url     : https://prove2.me/submissions/733f180e-eb50-4226-a4cd-5ad6a20fe948

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
theorem solution
    (Pi : Measure Real) [SigmaFinite Pi]
    (f : Real × Real → Real) (hf : Continuous f)
    (M : Real) (hbound : ∀ z : Real × Real, |f z| ≤ M)
    (hTI : IntegrableOn (fun y : Real => (Pi (Ioi y)).toReal) (Ici 0) volume)
    (hfin : ∀ᵐ y ∂volume.restrict (Ici (0 : Real)), Pi (Ioi y) < ⊤) :
    IntegrableOn (fun y : Real => ∫ z in Ioi y, f (z-y,y) ∂Pi) (Ici 0) volume := by
  let G := fun y : Real => ∫ z in Ioi y, f (z-y,y) ∂Pi
  let S := {p : Real × Real | p.1 < p.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  have hC : Continuous (fun p : Real × Real => f (p.2-p.1,p.1)) := by fun_prop
  have hh := (hC.measurable.indicator hS).stronglyMeasurable.integral_prod_right' (ν := Pi)
  have he : (fun y : Real => ∫ z, S.indicator
      (fun p : Real × Real => f (p.2-p.1,p.1)) (y,z) ∂Pi) = G := by
    funext y
    change _ = ∫ z in Ioi y, f (z-y,y) ∂Pi
    rw [← integral_indicator (measurableSet_Ioi (a := y))]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      by_cases hz : y < z <;> simp [S, Set.indicator, hz]
  rw [he] at hh
  change Integrable G (volume.restrict (Ici 0))
  apply (hTI.const_mul M).mono' hh.aestronglyMeasurable
  filter_upwards [hfin] with y hy
  letI : IsFiniteMeasure (Pi.restrict (Ioi y)) := isFiniteMeasure_restrict.mpr hy.ne
  have hb := norm_integral_le_of_norm_le_const
    (μ := Pi.restrict (Ioi y)) (f := fun z => f (z-y,y))
    (Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hbound (z-y,y))
  simpa [G,measureReal_def,Measure.restrict_apply_univ] using hb
