-- Prove2me | solution 1 for Kyprianou.Ch10.result_10_8_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:34:16.196279+00:00
-- url     : https://prove2.me/submissions/6a6cc71e-8dc4-491d-8afe-ab0406c6062a

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Theorems.hex_1e.hex_85.Thm_Kyprianou_Ch10_SupremumRepair_population_finite_barrier_from_progeny_exit
import Theorems.hex_59.hex_59.Thm_Kyprianou_Ch10_SupremumRepair_bounded_population_prob_from_actual_levy_scale
import Theorems.hex_b7.hex_3e.Thm_Kyprianou_Ch10_SupremumRepair_bounded_probability_root_classification
import Theorems.hex_7b.hex_32.Thm_Kyprianou_Ch10_result_10_7_v3
import Theorems.hex_c5.hex_0b.Thm_Kyprianou_Ch10_ProgenyClock_unkill_exponent_zero_rate
import Theorems.hex_9b.hex_3c.Thm_Kyprianou_Ch10_ProgenyClock_no_killing_exponent_forces_infinite_killing_time
import Theorems.hex_63.hex_a7.Thm_Kyprianou_Ch10_LampertiRepair_original_reverse_lamperti_complete_measurable
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Definitions.hex_45.hex_b5.Def_Kyprianou_Ch10_ProgenyExitRepairV2

section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (populationSup MechanismGrows IsScaleFunction upcross extinction scaleZ)

private theorem compact108FromDriver
    {Ω : Type} [MeasurableSpace Ω] {ΩX : Type} [MeasurableSpace ΩX]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (X : Levy.PositiveJumpPaths ΩX) (hX : Levy.HasLevyLaw X)
    (hL : HasKilledLaplaceExponent X (fun _ => (⊤ : Mass)) T)
    (hBranch : HasBranching Y) (hM : HasPathMarkov Y) (hR : HasCadlagPaths Y)
    (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y)
    (hId : HasIdentifiedMechanism Y T) (hk : T.killing = 0) (hg : MechanismGrows T)
    (h107 : Kyprianou.Ch10.Bridges.progenyExitIdentitiesV3 Y T) :
      (∀ (x a : Time), 0 < x → x ≤ a →
        ∀ W : Time → ℝ, Continuous W → IsScaleFunction T 0 W → 0 < W a →
        (Y.law x {w | populationSup Y w ≤ (a : Mass)}).toReal = W (a-x) / W a) ∧
      (∀ x : Time, 0 < x → Y.law x {w | populationSup Y w < ⊤} =
        Immigration.expNegExtended (Progeny.rightmostRoot (Mechanism.psi T) * (x : Mass))) ∧
      ((∀ x : Time, 0 < x → Y.law x {w | populationSup Y w < ⊤} = 1) ↔
        ¬ SupercriticalMechanism (Mechanism.psi T)) := by
  have hFin (x a : Time) (hx : 0 < x) (hxa : x ≤ a) (W : Time → ℝ)
      (hCW : Continuous W) (hW : IsScaleFunction T 0 W) (hWa : 0 < W a) :
      (Y.law x {w | populationSup Y w ≤ (a : Mass)}).toReal = W (a-x) / W a :=
    Kyprianou.Ch10.SupremumRepair.population_finite_barrier_from_progeny_exit Y T x a W hR hAbs hWa
      (h107 hBranch hM hR hAbs hId hk hg x a 0 hx hxa W hCW hW hWa).1
  have hWhole (x : Time) (hx : 0 < x) :=
    Kyprianou.Ch10.SupremumRepair.bounded_population_prob_from_actual_levy_scale Y T X hX hL hk hg hFin x hx
  exact ⟨hFin,hWhole,Kyprianou.Ch10.SupremumRepair.bounded_probability_root_classification Y T hk hg hWhole⟩
end

section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (IsScaleFunction MechanismGrows populationSup)
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup MechanismGrows IsScaleFunction upcross extinction scaleZ)
open scoped NNReal ENNReal Topology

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
  obtain ⟨D,mD,hD⟩ := Kyprianou.Ch10.LampertiRepair.original_reverse_lamperti_complete_measurable T Ω m Y hB hM
    ⟨fun x => (hR x).mono (fun _ hw => hw.1),fun x => (hR x).mono (fun _ hw => hw.2)⟩ hID
  letI : MeasurableSpace D := mD
  obtain ⟨_,X,ζ,_,hζ,hX,_,hExp,_,_,_⟩ := hD
  have ht := Kyprianou.Ch10.ProgenyClock.no_killing_exponent_forces_infinite_killing_time X ζ T hζ hExp hk
  have hL := Kyprianou.Ch10.ProgenyClock.unkill_exponent_zero_rate X ζ T hExp ht
  exact compact108FromDriver Y T X hX hL hB hM hR hAbs hID hk hg
    (Kyprianou.Ch10.result_10_7_v3 Ω m Y T)
end
