-- Prove2me | solution 1 for ProbabilityTheory.ae_pos_gammaMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:35:00.844968+00:00
-- url     : https://prove2.me/submissions/ab501a4d-a3dd-4a66-b792-319a83d53909

module
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_38.hex_ee.Def_StdSimplexMeasure_Radial
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Definitions.hex_00.hex_15.Def_Dirichlet_Gamma

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set
open scoped ENNReal Classical
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
namespace ProbabilityTheory
theorem _root_.solution (a r : ℝ) : ∀ᵐ t ∂gammaMeasure a r, 0 < t := by
  rw [gammaMeasure, ae_withDensity_iff
    (show Measurable (gammaPDF a r) from
      ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal a r))]
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
  intro h
  by_contra hn
  exact h (gammaPDF_of_neg (lt_of_le_of_ne (le_of_not_gt hn) ht))
end ProbabilityTheory
