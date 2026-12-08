-- Prove2me | solution 1 for Kyprianou.Ch10.result_10_12_v3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T03:56:08.550067+00:00
-- url     : https://prove2.me/submissions/4b71a3b9-9c52-4b9e-92fd-944a7f89de0c

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_73.hex_40.Def_Kyprianou_Ch10_Round21Conditioning
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_9a.hex_55.Thm_Kyprianou_Ch10_Grey_actual_population_finite_horizon_survival_limit
import Theorems.hex_0f.hex_e7.Thm_Kyprianou_Ch10_Grey_actual_scaled_branching_martingale
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Theorems.hex_02.hex_5b.Thm_Kyprianou_Ch10_Round9_population_density_integrates_to_one
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity conditional extinction)
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.Round9

/-- Theorem 10.12, repaired: the conditioned law is indexed by time.

The hypothesis bundle is that of the Proved path-space donor
`Kyprianou.Ch10.result_10_12_v2` (82b57164-4b49-5f98-9300-83f8f9c4548d): the
source bundle with `MechanismGrows T` and `GreyAtInfinity T` in place of the
two inline clauses, so the bundle here is at least as strong as the source
type.  Two changes to the source type are made and both are forced by the
interface.  First, the tilted law is indexed by time, because the
single-measure interface cannot carry a time-indexed family; the
single-measure form is refuted by
`Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts`.  Second, the
no-extinction clause is stated at each time as
`C.tilted t {omega | Y.process t omega = 0} = 0`, the honest form: the
density `exp(rho t) Y_t / x` vanishes exactly where the population is already
dead at time t, while the source clause
`C.tilted {omega | extinction Y omega < top} = 0` would ask a finite-time
tilt to vanish on paths that die later, which it does not.

The mass-one clause and the martingale clause of the source type are kept:
mass one becomes `C.tilted t univ = 1` for every t, and the filtration and
the martingale are carried by the family and by `F` respectively. -/
theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      MechanismGrows T → GreyAtInfinity T →
      ∀ x : Time, 0 < x →
        ∃ (C : Kyprianou.Ch10.Round21.ConditionedLawFamily Ω)
          (F : Filtration Time m),
          Kyprianou.Ch10.Round21.IsPopulationConditioningFamily Y ρ x C ∧
          (∀ (t : Time) (A : Set Ω),
            @MeasurableSet Ω (naturalPast Y t) A →
            C.tilted t A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) ∧
          (∀ t : Time, C.tilted t Set.univ = 1) ∧
          (∀ (t : Time) (A : Set Ω),
            @MeasurableSet Ω (naturalPast Y t) A →
            Tendsto (fun s : Time => conditional (Y.law x) A
              {ω | (t : Mass) + (s : Mass) < extinction Y ω}) atTop
              (nhds (C.tilted t A))) ∧
          (∀ t : Time, C.tilted t {ω | Y.process t ω = 0} = 0) ∧
          (∀ t : Time, F t = naturalPast Y t) ∧
          OriginalLawMartingaleClause Y F ρ x := by
  intro Ω m
  letI mΩ : MeasurableSpace Ω := m
  intro Y T ρ hB hM hCd hY hk hρ hn hg hGrey x hx
  obtain ⟨hmono, hle, hcoord⟩ := population_natural_past Y
  obtain ⟨F, hF, hMart⟩ :=
    actual_scaled_branching_martingale Y T hB hM hY hk ρ hρ hn x hx
  let C : Kyprianou.Ch10.Round21.ConditionedLawFamily Ω :=
    { original := Y.law x
      tilted := fun t => (Y.law x).withDensity (populationDensity Y ρ x t)
      original_probability := Y.probability x
      filtration := naturalPast Y
      filtration_increases := hmono }
  have hC (t : Time) : C.tilted t = (Y.law x).withDensity (populationDensity Y ρ x t) := by
    rfl
  refine ⟨C, F, ?_, ?_, ?_, ?_, ?_, hF, hMart⟩
  · unfold Kyprianou.Ch10.Round21.IsPopulationConditioningFamily
    refine ⟨rfl, fun t => rfl, ?_⟩
    intro t A ht hA
    rw [hC t]
    exact withDensity_apply (populationDensity Y ρ x t) (hle t A hA)
  · intro t A hA
    rw [hC t]
    exact withDensity_apply (populationDensity Y ρ x t) (hle t A hA)
  · intro t
    have hfm := actual_population_first_moment Y T hY hk ρ hρ hn x t hx
    have hs : Integrable (fun ω : Ω =>
        Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal) (Y.law x) :=
      hfm.1.const_mul _
    have hdiv : Integrable (fun ω : Ω =>
        (Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal) / (x : ℝ)) (Y.law x) := by
      have h2 : (fun ω : Ω =>
          (Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal) / (x : ℝ)) =
          (fun ω : Ω =>
            (Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal) * ((x : ℝ)⁻¹)) := by
        funext ω
        exact div_eq_mul_inv _ _
      rw [h2]
      exact hs.mul_const ((x : ℝ)⁻¹)
    have hExp : (∫ ω, Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal ∂ Y.law x) = (x : ℝ) := by
      rw [integral_const_mul, hfm.2]
      have he : Real.exp (ρ * (t : ℝ)) * Real.exp (-ρ * (t : ℝ)) = 1 := by
        rw [← Real.exp_add]
        have hz : ρ * (t : ℝ) + -ρ * (t : ℝ) = 0 := by ring
        rw [hz, Real.exp_zero]
      calc
        Real.exp (ρ * (t : ℝ)) * ((x : ℝ) * Real.exp (-ρ * (t : ℝ)))
            = (Real.exp (ρ * (t : ℝ)) * Real.exp (-ρ * (t : ℝ))) * (x : ℝ) := by ring
        _ = (x : ℝ) := by rw [he]; ring
    rw [hC t, withDensity_apply (populationDensity Y ρ x t) MeasurableSet.univ]
    rw [setLIntegral_univ]
    exact population_density_integrates_to_one Y ρ x t hx hdiv hExp
  · intro t A hA
    rw [hC t, withDensity_apply (populationDensity Y ρ x t) (hle t A hA)]
    exact actual_population_finite_horizon_survival_limit Y T hM hCd hY hk hg hGrey ρ hρ hn
      x t hx A hA
  · intro t
    rw [hC t, withDensity_apply (populationDensity Y ρ x t)
      (measurableSet_eq_fun (Y.measurable_coordinate t) (measurable_const : Measurable (fun _ : Ω => (0 : Mass))))]
    exact setLIntegral_eq_zero
      (measurableSet_eq_fun (Y.measurable_coordinate t)
        (measurable_const : Measurable (fun _ : Ω => (0 : Mass))))
      (fun ω hω => by
        have hz : Y.process t ω = 0 := Set.mem_setOf_eq.mp hω
        simp [populationDensity, hz])
