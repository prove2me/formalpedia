-- Prove2me | solution 1 for ShiftExample.inputPhi_testInput
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:16:27.274922+00:00
-- url     : https://prove2.me/submissions/0718ccd2-f3cf-486d-bfa6-71b552ef3db6

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_96.hex_0d.Def_ALCS_Examples_FinitePNotZeroClass

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open ShiftExample
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {φ : ℝ → ℝ} {A : Set ℝ}
namespace ShiftExample
theorem _root_.solution (t : ℝ) : inputPhi p t (testInput p t) = testOutput p t := by
  apply Lp.ext
  have hu : ⇑(testInput p t) =ᵐ[muPlus] (Set.Ico 0 t).indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hw : ⇑(testOutput p t) =ᵐ[muPlus] (Set.Ioc 0 t).indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  filter_upwards [inputPhi_congr t (testInput p t) hu, hw] with x e1 e2
  rw [e1, e2]
  by_cases hx : 0 < x ∧ x ≤ t
  · have h1 : t - x ∈ Set.Ico 0 t := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h2 : x ∈ Set.Ioc 0 t := hx
    rw [rawPhi_of_mem _ t x hx, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · have h2 : x ∉ Set.Ioc 0 t := hx
    rw [rawPhi_of_not _ t x hx, Set.indicator_of_notMem h2]
end ShiftExample
