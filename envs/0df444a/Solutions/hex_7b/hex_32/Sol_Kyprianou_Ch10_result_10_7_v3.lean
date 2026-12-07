-- Prove2me | solution 1 for Kyprianou.Ch10.result_10_7_v3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:28:40.684473+00:00
-- url     : https://prove2.me/submissions/52fb0749-54c3-48c5-8ee1-e1d3d6743a44
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_14.hex_92.Thm_Kyprianou_Ch10_ProgenyClock_original_population_exit_formulas_from_matched_driver_rewards
import Theorems.hex_b4.hex_cc.Thm_Kyprianou_Ch10_ProgenyClock_matched_reverse_lamperti_gives_actual_progeny_exit_rewards
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_9b.hex_3c.Thm_Kyprianou_Ch10_ProgenyClock_no_killing_exponent_forces_infinite_killing_time
import Theorems.hex_c5.hex_0b.Thm_Kyprianou_Ch10_ProgenyClock_unkill_exponent_zero_rate
import Theorems.hex_63.hex_a7.Thm_Kyprianou_Ch10_LampertiRepair_original_reverse_lamperti_complete_measurable
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Monotone

section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace populationSup)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3 discountedProgenyV3)

private theorem compact107Step1
    {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (X : Levy.PositiveJumpPaths D)
    (x a q : Time) (hx : 0 < x) (hxa : x ≤ a) (W : Time → ℝ)
    (hW : IsScaleFunction T q W) (hc : Continuous W)
    (hID : HasIdentifiedMechanism Y T) (hM : HasPathMarkov Y)
    (hR : HasCadlagPaths Y) (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y)
    (hX : Levy.HasLevyLaw X)
    (hLX : HasKilledLaplaceExponent X (fun _ : D => (⊤ : Mass)) T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (pr : D → Ω) (hPr : Measurable pr)
    (hProj : (X.law (x : ℝ)).map pr = Y.law x)
    (hMatch : ∀ᵐ w ∂X.law (x : ℝ), ∀ t : Time,
      lampertiReverse Y (pr w) t = Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w) :
    ((∫⁻ w in {w | upcross Y a w < extinction Y w},
        discountedProgenyV3 Y q w (upcross Y a w) ∂Y.law x).toReal =
        scaleZ q W (a-x) - W (a-x) * scaleZ q W a / W a) ∧
    ((∫⁻ w in LowerProgenyExitV3 Y a,
        discountedProgenyV3 Y q w (extinction Y w) ∂Y.law x).toReal =
        W (a-x) / W a) := by
  exact Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_matched_driver_rewards
    Y T X x a q hx hxa W hW hc hR hAbs hX hLX hk hg pr hPr hProj
    (Kyprianou.Ch10.ProgenyClock.matched_reverse_lamperti_gives_actual_progeny_exit_rewards Y T X
      x a q hx hxa hX hID hk hM hR hAbs pr hPr hProj hMatch)
end

section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace populationSup)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3 discountedProgenyV3)

private theorem compact107Step2
    {Ω D : Type} [MeasurableSpace Ω] [MeasurableSpace D]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (X : Levy.PositiveJumpPaths D)
    (x a q : Time) (hx : 0 < x) (hxa : x ≤ a) (W : Time → ℝ)
    (hW : IsScaleFunction T q W) (hc : Continuous W)
    (hID : HasIdentifiedMechanism Y T) (hM : HasPathMarkov Y)
    (hR : HasCadlagPaths Y) (hAbs : Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y)
    (hX : Levy.HasLevyLaw X)
    (ζ : D → Mass) (hζ : Measurable ζ) (hLX : HasKilledLaplaceExponent X ζ T)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (pr : D → Ω) (hPr : Measurable pr)
    (hProj : (X.law (x : ℝ)).map pr = Y.law x)
    (hMatch : ∀ᵐ w ∂X.law (x : ℝ), ∀ t : Time,
      Killing.atLifetime X.path (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t w =
        lampertiReverse Y (pr w) t) :
    ((∫⁻ w in {w | upcross Y a w < extinction Y w},
        discountedProgenyV3 Y q w (upcross Y a w) ∂Y.law x).toReal =
        scaleZ q W (a-x) - W (a-x) * scaleZ q W a / W a) ∧
    ((∫⁻ w in LowerProgenyExitV3 Y a,
        discountedProgenyV3 Y q w (extinction Y w) ∂Y.law x).toReal =
        W (a-x) / W a) := by
  have hζTop := Kyprianou.Ch10.ProgenyClock.no_killing_exponent_forces_infinite_killing_time X ζ T hζ hLX hk
  have hFull := Kyprianou.Ch10.ProgenyClock.unkill_exponent_zero_rate X ζ T hLX hζTop
  apply compact107Step1 Y T X
    x a q hx hxa W hW hc hID hM hR hAbs hX hFull hk hg pr hPr hProj
  filter_upwards [hMatch,hζTop (x : ℝ)] with w hw hz
  intro t
  simpa only [Killing.atLifetime,Killing.firstLifetime,hz,min_eq_left le_top] using (hw t).symm
end

section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace populationSup)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3 discountedProgenyV3)

private theorem compact107Step3
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hRev : ∃ (D : Type) (mD : MeasurableSpace D),
      letI : MeasurableSpace D := mD
      ∃ (pr : D → Ω) (X : Levy.PositiveJumpPaths D) (ζ : D → Mass),
        Measurable pr ∧ Measurable ζ ∧ Levy.HasLevyLaw X ∧
        HasKilledLaplaceExponent X ζ T ∧
        (∀ x : Time, 0 < x → (X.law (x : ℝ)).map pr = Y.law x) ∧
        (∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ), ∀ t : Time,
          Killing.atLifetime X.path (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t w =
            lampertiReverse Y (pr w) t)) :
    Kyprianou.Ch10.Bridges.progenyExitIdentitiesV3 Y T := by
  obtain ⟨D,mD,hD⟩ := hRev
  letI : MeasurableSpace D := mD
  obtain ⟨pr,X,ζ,hPr,hζ,hX,hLX,hProj,hMatch⟩ := hD
  intro _ hM hR hAbs hID hk hg x a q hx hxa W hc hW _
  exact compact107Step2 Y T X
    x a q hx hxa W hW hc hID hM hR hAbs hX ζ hζ hLX hk hg pr hPr (hProj x hx) (hMatch x hx)
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup MechanismGrows IsScaleFunction upcross extinction scaleZ)
open scoped NNReal ENNReal Topology

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Bridges.progenyExitIdentitiesV3 Y T := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro Y T hB hM hR hAbs hID hk hg
  obtain ⟨D,mD,hD⟩ := Kyprianou.Ch10.LampertiRepair.original_reverse_lamperti_complete_measurable T Ω m Y hB hM
    ⟨fun x => (hR x).mono (fun _ hw => hw.1),fun x => (hR x).mono (fun _ hw => hw.2)⟩ hID
  letI : MeasurableSpace D := mD
  obtain ⟨pr,X,ζ,hpr,hζ,hX,_,hExp,_,hProj,hPath⟩ := hD
  exact compact107Step3 Y T ⟨D,mD,pr,X,ζ,hpr,hζ,hX,hExp,hProj,hPath⟩ hB hM hR hAbs hID hk hg
end
