-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_initialValue
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:20:33.042533+00:00
-- url     : https://prove2.me/submissions/e3ddf9e5-cc8c-438f-8d13-2b72b237ade1

import Theorems.hex_c7.hex_00.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_initialValue_v2
import Mathlib
import Definitions.hex_5c.hex_07.Def_Kyprianou_Ch08_ScaleFramework
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem _root_.solution :
    ∀ (f : ℝ → ℝ) (β₀ : ℝ) (G : ℝ → ℝ) (c : ℝ),
  (∀ x : ℝ, 0 ≤ f x) →
  ContinuousOn f (Set.Ici (0 : ℝ)) →
  MonotoneOn f (Set.Ici (0 : ℝ)) →
  (∀ β : ℝ, β₀ < β →
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f x ∂volume) = G β) →
  Tendsto (fun β : ℝ => β * G β) atTop (𝓝 c) →
  f 0 = c := by
  first | exact (_root_.Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_initialValue_v2) | apply _root_.Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_initialValue_v2 <;> assumption

end Kyprianou.Ch08.StageB

