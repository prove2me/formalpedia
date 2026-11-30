-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.negativeRegularOccupationZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:51:59.897596+00:00
-- url     : https://prove2.me/submissions/ea7750e2-ee4e-4476-b1dd-7ad8ec965cdf

import Theorems.hex_e7.hex_e5.Thm_Kyprianou_Ch06_WorkerC_maximumContactJointVersion
import Theorems.hex_c7.hex_13.Thm_Kyprianou_Ch06_WorkerA_openRegularityZeroOppositeExtremumOccupation
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hr : IsRegularFor P X 0 (Iio 0)) :
    ∀ᵐ w ∂P, ∀ T : NNReal, (∫ s in Icc (0 : NNReal) T,
      if X s w = runningMaximum X s w then (1 : Real) else 0
        ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))) = 0 := by
  classical
  obtain ⟨C,hC,hCE⟩ := Kyprianou.Ch06.WorkerC.maximumContactJointVersion P X hX
  let μ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
  have hz := (Kyprianou.Ch06.WorkerA.openRegularityZeroOppositeExtremumOccupation P X hX).2 hr
  filter_upwards [hz,hCE] with w hw hc
  intro T
  have hm : Measurable (fun s : NNReal => if (s,w) ∈ C then (1 : ENNReal) else 0) :=
    Measurable.ite (hC.preimage (measurable_id.prodMk measurable_const))
      measurable_const measurable_const
  have hlin : (∫⁻ s, if (s,w) ∈ C then (1 : ENNReal) else 0 ∂μ) = 0 := by
    simpa only [hc] using hw
  have hAE := (lintegral_eq_zero_iff hm).mp hlin
  apply integral_eq_zero_of_ae
  filter_upwards [ae_mono Measure.restrict_le_self hAE] with s hs
  by_cases h : (s,w) ∈ C
  · simp [h] at hs
  · have hn : X s w ≠ runningMaximum X s w := fun hh => h ((hc s).mpr hh)
    simp [hn]
