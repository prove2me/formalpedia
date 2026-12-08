-- Prove2me | solution 1 for Noba2018.Periodic.barrier_construction
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:33:41.074433+00:00
-- url     : https://prove2.me/submissions/a22a474c-e707-4260-81a3-86ed5dc2f0c2

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_33.hex_c1.Thm_Noba2018_Periodic_barrier_construction_of_no_common_jumps
import Theorems.hex_7e.hex_06.Thm_Noba2018_Periodic_observation_measurability
import Theorems.hex_e0.hex_1a.Thm_Noba2018_Periodic_continuous_at_observations_of_no_fixed_jumps
import Theorems.hex_b4.hex_40.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_no_fixed_positive_time_jump_ae
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T) :
    ∀ x b : ℝ, 0 ≤ x → 0 ≤ b →
      IsPolicy L x T (barrierPayments L x b T) ∧
      (∀ ω n, barrierPayments L x b T n ω =
        max 0 (available L x T (barrierPayments L x b T) n ω-b)) ∧
      (∀ ω n, reserve L x T (barrierPayments L x b T) (T n ω) ω =
        min b (available L x T (barrierPayments L x b T) n ω)) := by
  have hObs := observation_measurability L hL r T hT
  have hCont := continuous_at_observations_of_no_fixed_jumps L r T hT
    (avram_wave5_01_actual_source_no_fixed_positive_time_jump_ae L)
  intro x b _ hb
  exact barrier_construction_of_no_common_jumps L r T hT hCont hObs.2.1 hObs.2.2 x b hb


