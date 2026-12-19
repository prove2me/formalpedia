-- Prove2me | solution 1 for PrimeGap186.fragment_mass_on_positive
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:11:51.563954+00:00
-- url     : https://prove2.me/submissions/34450344-7698-41f6-a81d-48612f65f5fe

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
namespace PrimeGap186
namespace PositiveMass
abbrev A := FiniteMeasure ℝ
def good (a : A) := (a : Measure ℝ) (Set.Ioi 0) = (a : Measure ℝ) Set.univ
lemma ms : MeasurableSet {a | good a} :=
  measurableSet_eq_fun ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe)
    ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe)
lemma emp (n : ℕ) (x : Fin n → ℝ) : good (weightedEmpirical n x) := by
  unfold good weightedEmpirical
  rw [FiniteMeasure.toMeasure_sum]
  simp only [Measure.coe_finsetSum, Finset.sum_apply]
  change (∑ i, ENNReal.ofReal (x i) * Measure.dirac (x i) (Set.Ioi 0)) =
    ∑ i, ENNReal.ofReal (x i) * Measure.dirac (x i) Set.univ
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 < x i
  · simp [Set.mem_Ioi,h]
  · simp [ENNReal.ofReal_of_nonpos (not_lt.mp h)]
lemma liftMap {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → A)
    (h : ∀ᵐ a ∂μ, good (f a)) : ∀ᵐ x ∂μ.map f, good x := by
  by_cases hf : AEMeasurable f μ
  · exact (ae_map_iff hf ms).mpr h
  · rw [Measure.map_of_not_aemeasurable hf]
    simp
lemma fragments (w : ℤ → A) (h : ∀ i, good (w i)) : good (finiteFragments w) := by
  classical
  let ν := Measure.sum (fun i => (w i : Measure ℝ))
  change good (if h : IsFiniteMeasure ν then (⟨ν,h⟩ : FiniteMeasure ℝ) else 0)
  by_cases hh : IsFiniteMeasure ν
  · erw [dif_pos hh]
    change ν (Set.Ioi 0) = ν Set.univ
    unfold ν
    rw [Measure.sum_apply _ measurableSet_Ioi, Measure.sum_apply _ MeasurableSet.univ]
    exact tsum_congr fun i => h i
  · erw [dif_neg hh]
    simp [good]
end PositiveMass
end PrimeGap186
open PrimeGap186.PositiveMass
open PrimeGap186
theorem solution (ζ : ℝ) :
    ∀ᵐ (a : FiniteMeasure ℝ) ∂fragmentLaw ζ, (a : Measure ℝ) (Set.Ioi 0) = (a : Measure ℝ) Set.univ := by
  apply liftMap
  let μ := fun i => finitePoissonLaw (cappedDyadicIntensity ζ i)
  change ∀ᵐ w ∂Measure.infinitePi μ, good (finiteFragments w)
  by_cases H : ∀ i, IsProbabilityMeasure (μ i)
  · let := H
    have hall : ∀ᵐ w ∂Measure.infinitePi μ, ∀ i, good (w i) := by
      apply ae_all_iff.mpr
      intro i
      have hi : ∀ᵐ x ∂μ i, good x := liftMap _ _ (ae_of_all _ fun p => emp _ _)
      exact (measurePreserving_eval_infinitePi μ i).quasiMeasurePreserving.ae hi
    filter_upwards [hall] with w hw using fragments w hw
  · rw [Measure.infinitePi, dif_neg H]
    simp
