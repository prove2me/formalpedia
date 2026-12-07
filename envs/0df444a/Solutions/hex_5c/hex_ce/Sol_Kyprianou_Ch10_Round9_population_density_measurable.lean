-- Prove2me | solution 1 for Kyprianou.Ch10.Round9.population_density_measurable
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T13:31:21.748481+00:00
-- url     : https://prove2.me/submissions/98f483d7-79fb-4253-8720-25231a49979f

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The population Doob h-transform density is measurable, and the tilted law it
defines is the with-density measure. -/
theorem solution :
    ∀ {Ω : Type*} [MeasurableSpace Ω]
      (Y : Kyprianou.Ch10.CSBPRaw Ω) (ρ : ℝ) (x t : Kyprianou.Ch10.Time),
      Measurable (Kyprianou.Ch10.StageDConditioning.populationDensity Y ρ x t) ∧
        ∀ A : Set Ω, MeasurableSet A →
          (Y.law x).withDensity
              (Kyprianou.Ch10.StageDConditioning.populationDensity Y ρ x t) A =
            ∫⁻ ω in A,
              Kyprianou.Ch10.StageDConditioning.populationDensity Y ρ x t ω ∂ Y.law x := by
  intro Ω _ Y ρ x t
  have h1 : Measurable (fun ω : Ω => (Y.process t ω).toReal) :=
    ENNReal.measurable_toReal.comp (Y.measurable_coordinate t)
  have h2 : Measurable (fun _ : Ω => Real.exp (ρ * (t : ℝ))) := measurable_const
  have h3 : Measurable (fun ω : Ω => Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal) :=
    h2.mul h1
  have h4 : Measurable (fun _ : Ω => (x : ℝ)⁻¹) := measurable_const.inv
  have h5 : Measurable
      (fun ω : Ω => Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal * (x : ℝ)⁻¹) :=
    h3.mul h4
  refine ⟨?_, ?_⟩
  · show Measurable (fun ω : Ω =>
        ENNReal.ofReal (Real.exp (ρ * (t : ℝ)) * (Y.process t ω).toReal / (x : ℝ)))
    exact ENNReal.measurable_ofReal.comp (by simpa only [div_eq_mul_inv] using h5)
  · intro A hA
    exact withDensity_apply
      (Kyprianou.Ch10.StageDConditioning.populationDensity Y ρ x t) hA
