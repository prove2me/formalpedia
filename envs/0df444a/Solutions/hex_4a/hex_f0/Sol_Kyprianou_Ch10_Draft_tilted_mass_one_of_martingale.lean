-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.tilted_mass_one_of_martingale
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T04:52:08.900422+00:00
-- url     : https://prove2.me/submissions/fdcb6464-5525-430e-ab71-306bfd0dd917

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_02.hex_5b.Thm_Kyprianou_Ch10_Round9_population_density_integrates_to_one
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity)

/-- Mass-one of the tilted law at each time, from the original-law martingale
clause (Round 21, Lane 3, helper H2).

The martingale clause + `starts_at` give the Bochner mean identity
`∫ exp(ρt) * Y_t = x`; `Round9.population_density_integrates_to_one`
(025b6553, live Proved) turns it into lintegral mass-one, i.e. the tilted
measure `(Y.law x).withDensity (populationDensity Y ρ x t)` is a probability
measure. The lintegral mass-one is NOT a conjunct of `result_10_12_v2` —
this is the derivation Lane 2's log required Lane 3 to run, not a citation
of a conjunct that is not there. -/
theorem solution {Ω : Type}
    [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (F : Filtration Time (inferInstance : MeasurableSpace Ω))
    (ρ : ℝ) (x : Time) (hx : 0 < x)
    (hMart : OriginalLawMartingaleClause Y F ρ x) :
    ∀ t : Time,
      IsProbabilityMeasure ((Y.law x).withDensity (populationDensity Y ρ x t)) := by
  haveI : IsProbabilityMeasure (Y.law x) := Y.probability x
  have hM : Martingale (fun (t : Time) (ω : Ω) =>
      Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal) F (Y.law x) := hMart
  -- `starts_at`: the process starts at `x` almost surely.
  have hmeas : MeasurableSet {ω : Ω | Y.process 0 ω = (x : Mass)} :=
    Y.measurable_coordinate 0 (measurableSet_singleton _)
  have h1 : ∀ᵐ ω ∂(Y.law x), Y.process 0 ω = (x : Mass) :=
    (MeasureTheory.ae_mem_iff_measure_eq hmeas.nullMeasurableSet).mpr
      ((Y.starts_at x).trans measure_univ.symm)
  have hM0 : (fun ω : Ω => Real.exp (ρ * ((0 : Time) : ℝ)) * (Y.process 0 ω).toReal)
      =ᵐ[Y.law x] (fun _ => (x : ℝ)) := by
    filter_upwards [h1] with ω hω
    rw [hω]
    simp
  have hmean0 : ∫ ω, Real.exp (ρ * ((0 : Time) : ℝ)) * (Y.process 0 ω).toReal
      ∂(Y.law x) = (x : ℝ) := by
    rw [integral_congr_ae hM0]
    simp
  -- The martingale has constant mean: `∫ M t = ∫ M 0 = x`.
  have hconst : ∀ t : Time,
      ∫ ω, Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal ∂(Y.law x) = (x : ℝ) := by
    intro t
    have h := hM.setIntegral_eq (i := 0) (j := t) zero_le
      (s := Set.univ) MeasurableSet.univ
    simp only [setIntegral_univ] at h
    exact h.symm.trans hmean0
  intro t
  have hInt : Integrable (fun ω : Ω =>
      Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal / (x : ℝ)) (Y.law x) :=
    (hM.integrable t).div_const _
  have hmass := Kyprianou.Ch10.Round9.population_density_integrates_to_one
    Y ρ x t hx hInt (hconst t)
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact hmass
