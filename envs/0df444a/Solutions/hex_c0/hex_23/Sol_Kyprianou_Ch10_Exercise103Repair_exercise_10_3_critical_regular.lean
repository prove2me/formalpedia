-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise103Repair.exercise_10_3_critical_regular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:16:56.957071+00:00
-- url     : https://prove2.me/submissions/3bc78b88-536a-4857-b96a-87f191ce59cc

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_c4.hex_62.Thm_Kyprianou_Ch10_Grey_critical_original_survival_infimum
import Theorems.hex_2f.hex_26.Thm_Kyprianou_Ch10_Grey_critical_divergence_from_dyadic_observers
import Theorems.hex_0f.hex_e7.Thm_Kyprianou_Ch10_Grey_actual_scaled_branching_martingale
import Theorems.hex_4b.hex_2c.Thm_Kyprianou_Ch10_Grey_finite_horizon_size_biased_laws_compatible

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning populationDensity)

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hT : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (hcrit : HasRightSlope (Mechanism.psi T) (0 : EReal))
    (hg : MechanismGrows T) (hG : GreyAtInfinity T)
    (x : Time) (hx : 0 < x) (C : Conditioning.CandidateLaw Ω)
    (hC : IsPopulationConditioning Y 0 x C)
    (hRC : ∀ᵐ w ∂C.tilted, ∀ t : Time,
      Tendsto (fun s : Time => Y.process s w) (nhdsWithin t (Ici t)) (nhds (Y.process t w))) :
    C.tilted {w | Tendsto (fun t : Time => Y.process t w) atTop (nhds ⊤)} = 1 := by
  have hS := critical_original_survival_infimum Y T hM hCd hT hk hcrit hg hG x
  have ha := critical_divergence_from_dyadic_observers Y T hM hT x hx C hC hS hRC
  obtain ⟨F,_,hMart⟩ := actual_scaled_branching_martingale Y T hB hM hT hk 0 (by simpa using hcrit) le_rfl x hx
  obtain ⟨hProb,_⟩ := finite_horizon_size_biased_laws_compatible Y 0 x hx F hMart
  have hMass : C.tilted univ = 1 := by
    rw [hC.2.2 1 univ zero_lt_one MeasurableSet.univ]
    rw [← withDensity_apply _ MeasurableSet.univ]
    letI := hProb 1
    exact measure_univ
  have hEq := measure_congr (μ := C.tilted) (s := {w | Tendsto (fun t : Time => Y.process t w) atTop (nhds ⊤)})
    (t := univ) (by filter_upwards [ha] with w hw; exact propext ⟨fun _ => trivial,fun _ => hw⟩)
  exact hEq.trans hMass
