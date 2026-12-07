-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.canonical_tilted_population_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:48:07.953236+00:00
-- url     : https://prove2.me/submissions/c476e456-debc-47f7-88b2-0278fe5c011e

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_09.hex_5b.Thm_Kyprianou_Ch10_Grey_canonical_population_horizon_laws
import Theorems.hex_0f.hex_e7.Thm_Kyprianou_Ch10_Grey_actual_scaled_branching_martingale
import Theorems.hex_4b.hex_2c.Thm_Kyprianou_Ch10_Grey_finite_horizon_size_biased_laws_compatible

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.StageDConditioning (populationDensity)

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hT : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (x : Time) (hx : 0 < x) :
    ∃ P : ProbabilityMeasure (Time → Mass),
      (P : Measure (Time → Mass)) {p | p 0 = (x : Mass)} = 1 ∧
      (∀ t : Time, (P : Measure (Time → Mass)).map (fun p => p t) =
        ((Y.law x).withDensity (populationDensity Y ρ x t)).map (Y.process t)) ∧
      ∀ t : Time, (P : Measure (Time → Mass)).map (fun p => fun s : Iic t => p s) =
        ((Y.law x).withDensity (populationDensity Y ρ x t)).map (fun w => fun s : Iic t => Y.process s.1 w) := by
  let Q := fun t => (Y.law x).withDensity (populationDensity Y ρ x t)
  obtain ⟨F,hF,hMart⟩ := actual_scaled_branching_martingale Y T hB hM hT hk ρ hρ hn x hx
  obtain ⟨hProb,hCons⟩ := finite_horizon_size_biased_laws_compatible Y ρ x hx F hMart
  obtain ⟨ν,hν,H⟩ := canonical_population_horizon_laws Y Q hProb
    (fun s t h A hA => hCons s t h A (hF s ▸ hA))
  let P : ProbabilityMeasure (Time → Mass) := ⟨ν,hν⟩
  have hEq (t : Time) : ν.map (fun p => p t) = (Q t).map (Y.process t) := by
    let e := fun (p : Iic t → Mass) => p ⟨t,mem_Iic.mpr le_rfl⟩
    have he : Measurable e := measurable_pi_apply _
    have hR : Measurable (fun (p : Time → Mass) (s : Iic t) => p s) :=
      measurable_pi_lambda _ fun _ => measurable_pi_apply _
    have hS : Measurable (fun (w : Ω) (s : Iic t) => Y.process s.1 w) :=
      measurable_pi_lambda _ fun s => Y.measurable_coordinate s.1
    have K := congrArg (Measure.map e) (H t)
    rw [Measure.map_map he hR,Measure.map_map he hS] at K
    exact K
  refine ⟨P,?_,hEq,H⟩
  have hxP : ∀ᵐ w ∂Y.law x, Y.process 0 w = (x : Mass) := by
    letI := Y.probability x
    exact (mem_ae_iff_prob_eq_one (measurableSet_eq_fun (Y.measurable_coordinate 0) measurable_const)).mpr (Y.starts_at x)
  have hxQ : ∀ᵐ w ∂Q 0, Y.process 0 w = (x : Mass) := (withDensity_absolutelyContinuous _ _).ae_le hxP
  have hx1 : (Q 0) {w | Y.process 0 w = (x : Mass)} = 1 := by
    letI := hProb 0
    exact (mem_ae_iff_prob_eq_one (measurableSet_eq_fun (Y.measurable_coordinate 0) measurable_const)).mp hxQ
  have K := congrArg (fun m : Measure Mass => m {(x : Mass)}) (hEq 0)
  rw [Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
    Measure.map_apply (Y.measurable_coordinate 0) (measurableSet_singleton _)] at K
  exact K.trans hx1
