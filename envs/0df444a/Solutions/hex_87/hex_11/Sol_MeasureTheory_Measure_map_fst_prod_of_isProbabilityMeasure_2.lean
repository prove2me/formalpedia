-- Prove2me | solution 2 for MeasureTheory.Measure.map_fst_prod_of_isProbabilityMeasure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:32:09.536485+00:00
-- url     : https://prove2.me/submissions/c6e3c738-c6a7-4df4-a669-7ae5fe6513ca

import Definitions.hex_d5.hex_71.Def_BicausalOT_MultiPeriod
import Definitions.hex_00.hex_5e.Def_BicausalOT_ValueRepresentation
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_85.hex_1e.Def_BicausalOT_FeasNonempty
set_option autoImplicit false
open MeasureTheory Set ENNReal
noncomputable section
theorem solution
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure ν] :
    (μ.prod ν).map Prod.fst = μ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
