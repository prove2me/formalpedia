-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.exercise102_solution_v3_final
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T06:52:29.911616+00:00
-- url     : https://prove2.me/submissions/b06e40ea-3742-4e99-bf72-37ce14d7166c

import Definitions.hex_71.hex_e4.Def_Kyprianou_Ch10_Exercise102SolutionV3
import Theorems.hex_1f.hex_f2.Thm_Kyprianou_Ch10_Exercise102Repair_exercise102_part_i_final
import Theorems.hex_ad.hex_ae.Thm_Kyprianou_Ch10_Exercise102Repair_actual_conditioned_levy_occupation_density
import Theorems.hex_2f.hex_0e.Thm_Kyprianou_Ch10_Exercise102Repair_exercise102_part_iii_final_s22

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution : Kyprianou.Ch10.Exercise102SolutionV3.Exercise102V3 := by
  refine ⟨Kyprianou.Ch10.Exercise102Repair.exercise102_part_i_final,?_,?_⟩
  · intro Ω m
    letI : MeasurableSpace Ω := m
    intro X T hX hL hk hs hg x hx C W hC hW B hB
    exact Kyprianou.Ch10.Exercise102Repair.actual_conditioned_levy_occupation_density
      X T hX hL hk hs hg x hx C W hC hW.1 hW.2.1 hW.2.2 B hB
  · intro Ω m
    letI : MeasurableSpace Ω := m
    intro X T hX hL hk hs hg hCritical x hx C W hC hW
    exact Kyprianou.Ch10.Exercise102Repair.exercise102_part_iii_final_s22
      X T hX hL hk hs hg hCritical x hx C hC W hW.1 hW.2.1 hW.2.2
