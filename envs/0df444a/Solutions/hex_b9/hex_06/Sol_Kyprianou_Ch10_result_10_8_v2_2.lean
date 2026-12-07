-- Prove2me | solution 2 for Kyprianou.Ch10.result_10_8_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:23:20.616137+00:00
-- url     : https://prove2.me/submissions/71600f83-9343-4a5e-8104-24a6752dd590

import Theorems.hex_76.hex_0b.Thm_Kyprianou_Ch10_LampertiRepair_actual_source_reverse_killed_path_law_all_positive_starts
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Theorems.hex_1e.hex_85.Thm_Kyprianou_Ch10_SupremumRepair_population_finite_barrier_from_progeny_exit
import Theorems.hex_59.hex_59.Thm_Kyprianou_Ch10_SupremumRepair_bounded_population_prob_from_actual_levy_scale
import Theorems.hex_b7.hex_3e.Thm_Kyprianou_Ch10_SupremumRepair_bounded_probability_root_classification
import Theorems.hex_9b.hex_3c.Thm_Kyprianou_Ch10_ProgenyClock_no_killing_exponent_forces_infinite_killing_time
import Theorems.hex_c5.hex_0b.Thm_Kyprianou_Ch10_ProgenyClock_unkill_exponent_zero_rate
import Theorems.hex_7b.hex_32.Thm_Kyprianou_Ch10_result_10_7_v3
import Definitions.hex_45.hex_b5.Def_Kyprianou_Ch10_ProgenyExitRepairV2

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (IsScaleFunction MechanismGrows populationSup)
open scoped Topology


theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y →
      HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T →
      (∀ (x a : Time), 0 < x → x ≤ a →
        ∀ W : Time → ℝ, Continuous W → IsScaleFunction T 0 W → 0 < W a →
        (Y.law x {ω | populationSup Y ω ≤ (a : Mass)}).toReal = W (a - x) / W a) ∧
      (∀ x : Time, 0 < x →
        Y.law x {ω | populationSup Y ω < ⊤} =
          Immigration.expNegExtended ((Progeny.rightmostRoot (Mechanism.psi T)) * (x : Mass))) ∧
      ((∀ x : Time, 0 < x → Y.law x {ω | populationSup Y ω < ⊤} = 1) ↔
        ¬ SupercriticalMechanism (Mechanism.psi T)) := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro Y T hB hM hR hAbs hID hk hg
  obtain ⟨D,mD,hD⟩ := Kyprianou.Ch10.LampertiRepair.actual_source_reverse_killed_path_law_all_positive_starts Y hB hM hR T hID
  letI : MeasurableSpace D := mD
  obtain ⟨X,ζ,hζ,hX,_,hExp,_,_⟩ := hD
  have ht := Kyprianou.Ch10.ProgenyClock.no_killing_exponent_forces_infinite_killing_time X ζ T hζ hExp hk
  have hL := Kyprianou.Ch10.ProgenyClock.unkill_exponent_zero_rate X ζ T hExp ht
  have h107 := Kyprianou.Ch10.result_10_7_v3 Ω m Y T
  have hFin (x a : Time) (hx : 0 < x) (hxa : x ≤ a) (W : Time → ℝ)
      (hCW : Continuous W) (hW : IsScaleFunction T 0 W) (hWa : 0 < W a) :
      (Y.law x {w | populationSup Y w ≤ (a : Mass)}).toReal = W (a-x) / W a :=
    Kyprianou.Ch10.SupremumRepair.population_finite_barrier_from_progeny_exit Y T x a W hR hAbs hWa
      (h107 hB hM hR hAbs hID hk hg x a 0 hx hxa W hCW hW hWa).1
  have hWhole (x : Time) (hx : 0 < x) :=
    Kyprianou.Ch10.SupremumRepair.bounded_population_prob_from_actual_levy_scale Y T X hX hL hk hg hFin x hx
  exact ⟨hFin,hWhole,Kyprianou.Ch10.SupremumRepair.bounded_probability_root_classification Y T hk hg hWhole⟩

