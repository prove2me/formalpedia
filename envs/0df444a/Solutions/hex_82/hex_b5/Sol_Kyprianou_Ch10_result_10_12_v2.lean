-- Prove2me | solution 1 for Kyprianou.Ch10.result_10_12_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T16:15:42.161771+00:00
-- url     : https://prove2.me/submissions/0d9efb83-167c-439b-a595-c155f77d9ba0

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_0f.hex_e7.Thm_Kyprianou_Ch10_Grey_actual_scaled_branching_martingale
import Theorems.hex_4b.hex_2c.Thm_Kyprianou_Ch10_Grey_finite_horizon_size_biased_laws_compatible
import Theorems.hex_09.hex_5b.Thm_Kyprianou_Ch10_Grey_canonical_population_horizon_laws
import Theorems.hex_28.hex_c3.Thm_Kyprianou_Ch10_Grey_reconstructed_population_horizon_laws
import Theorems.hex_64.hex_c7.Thm_Kyprianou_Ch10_Grey_reconstructed_population_survives_forever
import Theorems.hex_9a.hex_55.Thm_Kyprianou_Ch10_Grey_actual_population_finite_horizon_survival_limit
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity conditional extinction)
open Kyprianou.Ch10.Grey

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      MechanismGrows T → GreyAtInfinity T →
      ∀ x : Time, 0 < x →
        ∃ (ν : Measure (Time → Mass)) (U : (Time → Mass) → Time → Mass)
          (F : Filtration Time m),
          IsProbabilityMeasure ν ∧ (∀ t : Time, Measurable (fun p => U p t)) ∧
          (∀ t : Time, ν.map (fun p => fun s : Iic t => U p s) =
            ((Y.law x).withDensity (populationDensity Y ρ x t)).map
              (fun w => fun s : Iic t => Y.process s.1 w)) ∧
          (∀ (t : Time) (A : Set Ω), MeasurableSet[naturalPast Y t] A →
            Tendsto (fun s : Time => conditional (Y.law x) A
              {w | (t : Mass)+(s : Mass) < extinction Y w}) atTop
              (nhds (((Y.law x).withDensity (populationDensity Y ρ x t)) A))) ∧
          (∀ᵐ p ∂ν, ∀ t : Time, U p t ≠ 0) ∧
          (∀ t : Time, F t = naturalPast Y t) ∧ OriginalLawMartingaleClause Y F ρ x := by
  intro Ω m
  letI mΩ : MeasurableSpace Ω := m
  intro Y T ρ hB hM hCd hY hk hρ hn hg hGrey x hx
  obtain ⟨F,hF,hMart⟩ := actual_scaled_branching_martingale Y T hB hM hY hk ρ hρ hn x hx
  obtain ⟨hQ,hCons0⟩ := finite_horizon_size_biased_laws_compatible Y ρ x hx F hMart
  let Q := fun t => (Y.law x).withDensity (populationDensity Y ρ x t)
  have hCons (s t : Time) (hst : s ≤ t) (A : Set Ω) (hA : MeasurableSet[naturalPast Y s] A) :
      Q t A = Q s A := hCons0 s t hst A ((hF s).symm ▸ hA)
  obtain ⟨ν,hν,hprefix⟩ := canonical_population_horizon_laws Y Q hQ hCons
  obtain ⟨hMeas,hLaw⟩ := reconstructed_population_horizon_laws Y x hCd ν Q
    (fun _ => withDensity_absolutelyContinuous _ _) hCons hprefix
  have hAlive := reconstructed_population_survives_forever Y T hM hY ρ x ν hprefix
  refine ⟨ν,_,F,hν,hMeas,hLaw,?_,hAlive,hF,hMart⟩
  intro t A hA
  obtain ⟨_,hTop,_⟩ := population_natural_past Y
  rw [withDensity_apply _ (hTop t A hA)]
  exact actual_population_finite_horizon_survival_limit Y T hM hCd hY hk hg hGrey ρ hρ hn x t hx A hA
