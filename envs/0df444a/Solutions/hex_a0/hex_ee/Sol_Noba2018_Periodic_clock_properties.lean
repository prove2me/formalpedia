-- Prove2me | solution 1 for Noba2018.Periodic.clock_properties
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:10:52.816837+00:00
-- url     : https://prove2.me/submissions/6b63b7c4-d567-4b7b-a8e4-62c771d628d9

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_7e.hex_06.Thm_Noba2018_Periodic_observation_measurability
import Theorems.hex_7c.hex_74.Thm_Noba2018_Periodic_first_observation_hasLaw
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry
import Theorems.hex_60.hex_30.Thm_Noba2018_Periodic_observation_increment_map_restrict
import Theorems.hex_51.hex_07.Thm_Noba2018_Periodic_finite_grid_observation_increment_hasLaw
import Theorems.hex_88.hex_08.Thm_Noba2018_Periodic_hasLaw_of_eventually_constant_limit
import Theorems.hex_77.hex_ff.Thm_Noba2018_Periodic_observation_increment_hasLaw_at_stops_of_grid
import Theorems.hex_b1.hex_d6.Thm_Noba2018_Periodic_interarrival_hasLaw_of_stopped_increment
import Theorems.hex_e0.hex_1a.Thm_Noba2018_Periodic_continuous_at_observations_of_no_fixed_jumps
import Theorems.hex_b4.hex_40.Thm_AvramDividend_Classical_avram_wave5_01_actual_source_no_fixed_positive_time_jump_ae

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r : ℝ) (hr : 0 < r) (T : ℕ → Ω → ℝ≥0)
    (hT : IsObservationClock L r T) :
    (∀ n, HasLaw (fun ω => ((T (n+1) ω : ℝ)-(T n ω : ℝ)))
      (expMeasure r) P) ∧
    HasLaw (fun ω => (T 0 ω : ℝ)) (expMeasure r) P ∧
    (∀ᵐ ω ∂P, ∀ n, ContinuousAt (fun t => L.X t ω) (T n ω)) := by
  letI : IsProbabilityMeasure P := L.isProbability
  have hGeo (ω : Ω) := count_path_geometry T ω (hT.2.2.1 ω).2.1 (hT.2.2.1 ω).2.2
  have hGrid (S : Ω → ℝ≥0) (g : Finset ℝ≥0) (hg : ∀ ω, S ω ∈ g)
      (hm : ∀ s ∈ g, MeasurableSet[𝓕 s] {ω | S ω = s}) (u : ℝ≥0) :
      HasLaw (fun ω => count T (S ω+u) ω-count T (S ω) ω)
        (poissonMeasure (Real.toNNReal r*u)) P := by
    refine finite_grid_observation_increment_hasLaw L r T hT S g hg hm u ?_
    intro s A hA
    have hh : s ≤ s+u := le_add_of_nonneg_right (zero_le : 0 ≤ u)
    simpa using observation_increment_map_restrict L r T hT s (s+u) hh A hA
  have hStop (n : ℕ) : IsStoppingTime 𝓕 (fun ω => (T n ω : WithTop ℝ≥0)) := by
    intro t
    change MeasurableSet[𝓕 t] {ω | (T n ω : WithTop ℝ≥0) ≤ t}
    simpa only [WithTop.coe_le_coe] using (observation_measurability L hL r T hT).2.1 n t
  have hInc (n : ℕ) (u : ℝ≥0) :
      HasLaw (fun ω => count T (T n ω+u) ω-count T (T n ω) ω)
        (poissonMeasure (Real.toNNReal r*u)) P :=
    observation_increment_hasLaw_at_stops_of_grid L r T hT
      (fun ω => (hGeo ω).1) (fun ω => (hGeo ω).2) hGrid
      (hasLaw_of_eventually_constant_limit P) (T n) (hT.2.1 n) (hStop n) u
  exact ⟨interarrival_hasLaw_of_stopped_increment L r T hT (fun ω => (hGeo ω).1) hInc,
    first_observation_hasLaw L r T hT,
    continuous_at_observations_of_no_fixed_jumps L r T hT
      (avram_wave5_01_actual_source_no_fixed_positive_time_jump_ae L)⟩
