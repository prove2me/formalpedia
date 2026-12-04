-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_finite
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T15:58:59.53695+00:00
-- url     : https://prove2.me/submissions/5d9d0f43-20e1-44d1-8ef4-99c043cbb1ef

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_e0.hex_a1.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_kernel
import Theorems.hex_8c.hex_64.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_sandwich
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

theorem solution :
    ∀ (f : ℝ → ℝ) (β₀ : ℝ) (G : ℝ → ℝ) (L : ℝ),
  (∀ x : ℝ, 0 ≤ f x) →
  ContinuousOn f (Set.Ici (0 : ℝ)) →
  MonotoneOn f (Set.Ici (0 : ℝ)) →
  (∀ β : ℝ, β₀ < β →
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * f x) (Set.Ioi (0 : ℝ)) volume ∧
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * x) * f x ∂volume) = G β) →
  Tendsto (fun β : ℝ => β ^ 2 * G β - β * f 0) atTop (𝓝 L) →
  Kyprianou.Ch08.HasExtendedRightSlope f (L : EReal) := by
  intro f β₀ G L hnn hcont hmono hLap hΦ
  exact Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_sandwich
    f β₀ G L hnn hcont hmono hLap
    (Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_kernel
      f β₀ G L hnn hcont hmono hLap hΦ)
