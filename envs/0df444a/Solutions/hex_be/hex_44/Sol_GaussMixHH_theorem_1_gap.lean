-- Prove2me | solution 1 for GaussMixHH.theorem_1_gap
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:32:12.129022+00:00
-- url     : https://prove2.me/submissions/4c1946af-2f1a-45e2-8a29-0199950a44a7

import Mathlib
import Definitions.hex_10.hex_05.Def_GaussMixHH_CenterModel
import Definitions.hex_15.hex_0b.Def_GaussMixHH_Gapped

open MeasureTheory GaussMixHH

theorem solution (n : ℕ) (εdist Δmin : ℝ) (D : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure D] (z : EuclideanSpace ℝ (Fin n)) (hε : 0 < εdist)
    (hΔ : 2 * εdist < Δmin) (hD : IsSeparatedAtomic Δmin D) :
    ((∀ μ ∈ Supp D, εdist < dist μ z) →
      IsGapped εdist (radialLaw D z) ∧ nearMass εdist (radialLaw D z) = 0) ∧
    (∀ μ ∈ Supp D, dist μ z ≤ εdist / 2 →
      IsGapped εdist (radialLaw D z) ∧ nearMass εdist (radialLaw D z) = (D {μ}).toReal) := by
  have hm : Measurable (fun x => dist x z) := measurable_id.dist measurable_const
  have hatoms : ∀ᵐ x ∂D, x ∈ Supp D := ae_iff.mpr hD.1
  -- Identify the near event on the atoms; its values elsewhere do not affect the law.
  have gap_of_split (s : Set (EuclideanSpace ℝ (Fin n)))
      (hs : ∀ x ∈ Supp D, (x ∈ s ∧ dist x z ≤ εdist / 2) ∨
                          (x ∉ s ∧ εdist < dist x z)) :
      IsGapped εdist (radialLaw D z) ∧ nearMass εdist (radialLaw D z) = (D s).toReal := by
    constructor
    · rw [IsGapped, radialLaw,
        Measure.map_apply hm (measurableSet_Icc.union measurableSet_Ici).compl]
      refine measure_mono_null ?_ hD.1
      intro x hx hxD
      apply hx
      rcases hs x hxD with ⟨_, hnear⟩ | ⟨_, hfar⟩
      · exact Or.inl ⟨dist_nonneg, hnear⟩
      · exact Or.inr hfar.le
    · rw [nearMass, radialLaw, Measure.map_apply hm measurableSet_Icc]
      refine congrArg ENNReal.toReal (measure_congr ?_)
      filter_upwards [hatoms] with x hx
      apply propext
      change dist x z ∈ Set.Icc 0 (εdist / 2) ↔ x ∈ s
      rcases hs x hx with ⟨hxs, hnear⟩ | ⟨hxs, hfar⟩
      · exact iff_of_true ⟨dist_nonneg, hnear⟩ hxs
      · exact iff_of_false (fun h => (half_lt_self hε).trans hfar |>.not_ge h.2) hxs
  constructor
  · intro hfar
    simpa using gap_of_split ∅ (fun x hx => Or.inr ⟨Set.notMem_empty x, hfar x hx⟩)
  · intro μ hμ hnear
    apply gap_of_split {μ}
    intro x hx
    by_cases heq : x = μ
    · subst x
      exact Or.inl ⟨rfl, hnear⟩
    · refine Or.inr ⟨heq, ?_⟩
      have hsep := (hD.2 x hx μ hμ heq).trans (dist_triangle_right x μ z)
      linarith
