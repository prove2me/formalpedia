-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_result8_11_i_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:10:25.346912+00:00
-- url     : https://prove2.me/submissions/2c006119-c040-408f-98ed-0e5e7dbefceb

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_a6.hex_15.Thm_Kyprianou_Ch08_StageB_sourceSupremumPotentialRightScaleDerivativeV1
import Theorems.hex_63.hex_ed.Thm_Kyprianou_Ch08_StageB_sourceSingularSupremumPotentialV1
import Theorems.hex_1c.hex_23.Thm_Kyprianou_Ch08_StageB_supremumReflectedPotentialNonsingularV1
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution : result8_11_i := by
  intro Ω _ P _ D ψ W hψ hW q x a hq ha hx hxa
  obtain ⟨hda,_,hda0,hdapos,hdasing⟩ :=
    sourceSupremumPotentialRightScaleDerivativeV1 Ω P D ψ W hψ hW q a hq ha
  refine ⟨hda,?_⟩
  by_cases hz : derivWithin (W q) (Ici a) a = 0
  · have hqz := (hdasing hz).1
    subst q
    have hpos (r : ℝ) (hr : 0 < r) :=
      (sourceSupremumPotentialRightScaleDerivativeV1 Ω P D ψ W hψ hW r a hr.le ha).2.2.2.1 hr
    obtain ⟨U,hU,hU0,hUlim⟩ :=
      sourceSingularSupremumPotentialV1 Ω P D ψ W hψ hW x a ha hx hxa hz
        (fun r hr => supremumReflectedPotentialNonsingularV1 Ω P D ψ W hψ hW
          r x a hr.le ha hx hxa (hpos r hr))
    exact ⟨U,hU,fun h => (h hz).elim,fun _ => ⟨rfl,hU0,fun n => hpos _ (by positivity),hUlim⟩⟩
  · have hp := lt_of_le_of_ne hda0 (Ne.symm hz)
    exact ⟨_,supremumReflectedPotentialNonsingularV1 Ω P D ψ W hψ hW q x a hq ha hx hxa hp,
      fun _ => rfl,fun h => (hz h).elim⟩
