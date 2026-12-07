-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.prm_piece_count_measurable_law_ref
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T10:59:58.374099+00:00
-- url     : https://prove2.me/submissions/8b38ed56-fce1-4d58-839a-92ead44ed578

import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_68.hex_0e.Def_LeanLevy_RandomMeasure_PoissonPointFamily
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

/-- The count-to-natural map `x ↦ ⌊x.toReal⌋₊` is measurable.
NOTE (round 1): there is NO `ENNReal.toNat` in Mathlib v4.33.1 — the name does not
exist, so the count is taken with `Nat.floor ∘ ENNReal.toReal` instead. -/
theorem measurable_natFloor_toReal :
    Measurable (fun x : ℝ≥0∞ => ⌊ENNReal.toReal x⌋₊) :=
  Nat.measurable_floor.comp ENNReal.measurable_toReal

theorem _root_.solution
    {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {ν : Measure ℝ} [SigmaFinite ν]
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P ν) :
    ∃ K : ℕ → Ω₀ → ℕ,
      (∀ k, Measurable (K k)) ∧
      (∀ k, ProbabilityTheory.HasLaw (K k)
        (ProbabilityTheory.poissonMeasure
          ((LevyStochCalc.Poisson.referenceIntensity ν
            (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)).toNNReal)) P) ∧
      (∀ k, ∀ᵐ ω ∂P, (K k ω : ℝ≥0∞) =
        N.N ω (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)) := by
  classical
  refine ⟨fun k ω =>
      ⌊ENNReal.toReal
        ((N.N ω) (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k))⌋₊,
    ?_, ?_, ?_⟩
  · intro k
    exact measurable_natFloor_toReal.comp
      (N.measurable_eval
        (ProbabilityTheory.measurableSet_prmPiece (m := (volume : Measure ℝ).prod ν)))
  · intro k
    have hfin : LevyStochCalc.Poisson.referenceIntensity ν
        (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k) ≠ ⊤ := by
      have hle : LevyStochCalc.Poisson.referenceIntensity ν
          (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)
          ≤ ((volume : Measure ℝ).prod ν)
            (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k) := by
        show ((volume.restrict (Set.Ici (0 : ℝ))).prod ν)
            (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)
          ≤ ((volume : Measure ℝ).prod ν)
            (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)
        gcongr
        · exact MeasureTheory.Measure.restrict_le_self
      exact ne_top_of_le_ne_top
        (ProbabilityTheory.measure_prmPiece_lt_top (m := (volume : Measure ℝ).prod ν)).ne hle
    have hmeas : Measurable
        (fun ω => N.N ω (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)) :=
      N.measurable_eval
        (ProbabilityTheory.measurableSet_prmPiece (m := (volume : Measure ℝ).prod ν))
    have hlaw := N.poisson_law
      (ProbabilityTheory.measurableSet_prmPiece (m := (volume : Measure ℝ).prod ν)) hfin
    refine ⟨?_, ?_⟩
    · exact (measurable_natFloor_toReal.comp hmeas).aemeasurable
    · show P.map (fun ω =>
          ⌊ENNReal.toReal
            ((N.N ω) (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k))⌋₊)
          = ProbabilityTheory.poissonMeasure
            ((LevyStochCalc.Poisson.referenceIntensity ν
              (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)).toNNReal)
      have hmap : P.map (fun ω =>
            ⌊ENNReal.toReal
              ((N.N ω) (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k))⌋₊)
          = (P.map (fun ω =>
              N.N ω (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k))).map
            (fun x : ℝ≥0∞ => ⌊ENNReal.toReal x⌋₊) := by
        rw [MeasureTheory.Measure.map_map measurable_natFloor_toReal hmeas]
        rfl
      rw [hmap, hlaw]
      show ((ProbabilityTheory.poissonMeasure
          ((LevyStochCalc.Poisson.referenceIntensity ν
            (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)).toNNReal)).map
          (fun n : ℕ => (n : ℝ≥0∞))).map (fun x : ℝ≥0∞ => ⌊ENNReal.toReal x⌋₊)
        = ProbabilityTheory.poissonMeasure
          ((LevyStochCalc.Poisson.referenceIntensity ν
            (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)).toNNReal)
      rw [MeasureTheory.Measure.map_map measurable_natFloor_toReal
        (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞)))]
      have hcomp : (fun x : ℝ≥0∞ => ⌊ENNReal.toReal x⌋₊) ∘ (fun n : ℕ => (n : ℝ≥0∞))
          = id := by
        funext n
        simp
      rw [hcomp, MeasureTheory.Measure.map_id]
  · intro k
    have hfin : LevyStochCalc.Poisson.referenceIntensity ν
        (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k) ≠ ⊤ := by
      have hle : LevyStochCalc.Poisson.referenceIntensity ν
          (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)
          ≤ ((volume : Measure ℝ).prod ν)
            (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k) := by
        show ((volume.restrict (Set.Ici (0 : ℝ))).prod ν)
            (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)
          ≤ ((volume : Measure ℝ).prod ν)
            (ProbabilityTheory.prmPiece ((volume : Measure ℝ).prod ν) k)
        gcongr
        · exact MeasureTheory.Measure.restrict_le_self
      exact ne_top_of_le_ne_top
        (ProbabilityTheory.measure_prmPiece_lt_top (m := (volume : Measure ℝ).prod ν)).ne hle
    filter_upwards [N.integer_valued
      (ProbabilityTheory.measurableSet_prmPiece (m := (volume : Measure ℝ).prod ν)) hfin]
      with ω hω
    obtain ⟨n, hn⟩ := hω
    rw [hn]
    simp

end Levy
end Ch10
end Kyprianou
