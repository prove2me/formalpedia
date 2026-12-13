-- Prove2me | solution 1 for RefractedLevy2010.appendix23
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:32:35.980218+00:00
-- url     : https://prove2.me/submissions/e25f5c78-6b84-4654-894b-c41b47c9041f

import Theorems.hex_e8.hex_a7.Thm_RefractedLevy2010_Bridges_classicalUpperExitExact
import Theorems.hex_3f.hex_5a.Thm_RefractedLevy2010_Bridges_classicalBandDensity
import Theorems.hex_aa.hex_99.Thm_RefractedLevy2010_Bridges_classicalOvershoot
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a : ℝ) (ha : 0 < a) :
    (∀ x ≤ a, let U := baseProcess X x
      exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} = W x / W a) ∧
    (∀ x ∈ Icc 0 a, let U := baseProcess X x
      HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
        (baseDensity W a x)) ∧
    (∀ x ∈ Icc 0 a, ∀ f g : ℝ → ℝ,
      Measurable f → Measurable g →
      (∀ y, 0 ≤ f y ∧ 0 ≤ g y) →
      (∃ M : ℝ, ∀ y, f y ≤ M ∧ g y ≤ M) →
      (X.BoundedVariation ∨ f 0 * g 0 = 0) →
      let U := baseProcess X x
      (∫ ω, if lower U 0 ω < upper U a ω then
        Real.exp (-q*(lower U 0 ω).toReal) *
          f (U (lower U 0 ω).toNNReal ω) *
          g (leftValue U (lower U 0 ω).toNNReal ω) else 0 ∂P) =
        ∫ y in Icc 0 a, (∫ s in Iio (-y), f (y+s) * g y ∂X.ν) *
          baseDensity W a x y) := by exact ⟨RefractedLevy2010.Bridges.classicalUpperExitExact X hX q hq W hW a ha,
    RefractedLevy2010.Bridges.classicalBandDensity X hX q hq W hW a ha,
    RefractedLevy2010.Bridges.classicalOvershoot X hcomplete hX q hq W hW a ha⟩
