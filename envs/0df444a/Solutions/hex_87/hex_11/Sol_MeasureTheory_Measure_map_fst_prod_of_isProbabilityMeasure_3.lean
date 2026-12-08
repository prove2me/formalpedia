-- Prove2me | solution 3 for MeasureTheory.Measure.map_fst_prod_of_isProbabilityMeasure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:20:11.898273+00:00
-- url     : https://prove2.me/submissions/49657183-f09f-467a-82e4-13a8f8d75f5f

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold prod; try unfold map; try unfold Prod.fst; first | rfl | ring | abel | norm_num | simp_all | grind)
