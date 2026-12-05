-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_stable_downward_overshoot_beta_prime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:11:29.252351+00:00
-- url     : https://prove2.me/submissions/e6b6c7e6-302c-44b8-84f3-7b68f6bf2225

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_a9.hex_30.Thm_Kyprianou_Ch08_StageB_source_stable_completed_model
import Theorems.hex_98.hex_a1.Thm_Kyprianou_Ch08_StageB_source_completed_downward_terminal_position
import Theorems.hex_09.hex_48.Thm_Kyprianou_Ch08_StageB_stable_one_sided_overshoot_beta_prime

open MeasureTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (α : ℝ) (hα : 1 < α ∧ α < 2)
    (hStable : IsLaplaceExponent (SpectrallyNegativeModel.toData P D)
      (fun β : ℝ => β ^ α))
    (a y : ℝ) (ha : 0 < a) (hy : 0 ≤ y) :
    let T := tauMinus (shifted D.X a) 0
    (P {w | T w ≠ ⊤ ∧ -(a + D.X ((T w).untopD 0) w) ≤ y}).toReal =
      stableOvershootCDF α (y/a) := by
  letI : IsProbabilityMeasure P.completion :=
    ⟨show P (Set.univ : Set Ω) = 1 from MeasureTheory.measure_univ⟩
  obtain ⟨hX,hMG,hCF⟩ := source_stable_completed_model Ω P D α hStable
  obtain ⟨hT,hY⟩ := source_completed_downward_terminal_position Ω P D a
  exact stable_one_sided_overshoot_beta_prime P.completion D.X hX
    (fun θ => -Kyprianou.Ch01.levyTripleExponent D.triplet θ) hCF α hα hMG a y ha hy hT hY
