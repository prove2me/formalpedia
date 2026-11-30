-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateWholePathAEMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:43:46.659416+00:00
-- url     : https://prove2.me/submissions/e4f4f3af-c26e-4eea-a563-fb9cf732b79d

import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : NNReal → Ω → ℝ) (hX : IsLevyProcess X P) (hY : IsLevyProcess Y P) :
    AEMeasurable (fun w t => (X t w,Y t w)) P := by
  have hx := Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P X hX.cadlag_ae
    (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P X hX)
  have hy := Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hY.cadlag_ae
    (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hY)
  let f : ((NNReal → ℝ) × (NNReal → ℝ)) → NNReal → ℝ × ℝ :=
    fun p t => (p.1 t,p.2 t)
  have hf : Measurable f := measurable_pi_lambda _ fun t =>
    ((measurable_pi_apply t).comp measurable_fst).prodMk
      ((measurable_pi_apply t).comp measurable_snd)
  exact hf.comp_aemeasurable (hx.prodMk hy)
