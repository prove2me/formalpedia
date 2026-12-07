-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.quantile_transport
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T16:18:16.146512+00:00
-- url     : https://prove2.me/submissions/fd352c40-2ea9-450c-ad8f-b53b18fdfc8d

import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open Classical
open scoped Topology
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou
namespace Ch10
namespace Levy

/-- The quantile set `{x | u ≤ F x}` is nonempty for `u ∈ (0, 1)`: `F → 1` at `+∞`. -/
theorem quantile_set_nonempty (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    {x : ℝ | u ≤ ProbabilityTheory.cdf μ x}.Nonempty := by
  have hlim : ∀ᶠ x in Filter.atTop, u < ProbabilityTheory.cdf μ x :=
    (ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu.2)
  obtain ⟨x, hx⟩ := hlim.exists
  exact ⟨x, le_of_lt hx⟩

/-- The quantile set `{x | u ≤ F x}` is bounded below for `u ∈ (0, 1)`: `F → 0` at `-∞`. -/
theorem quantile_set_bddBelow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    BddBelow {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} := by
  have hlim : ∀ᶠ x in Filter.atBot, ProbabilityTheory.cdf μ x < u :=
    (ProbabilityTheory.tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu.1)
  obtain ⟨a, ha⟩ := hlim.exists
  refine ⟨a, ?_⟩
  intro x hx
  by_contra hlt
  push_neg at hlt
  have hle : ProbabilityTheory.cdf μ x ≤ ProbabilityTheory.cdf μ a :=
    ProbabilityTheory.monotone_cdf μ hlt.le
  exact absurd (lt_of_le_of_lt hle ha) (not_lt_of_ge hx)

/-- The quantile `Q u := sInf {x | u ≤ F x}` (for `u ∈ (0,1)`) satisfies
`Q u ≤ x ↔ u ≤ F x`. The forward direction uses right-continuity of `F`:
approximate `Q u` from above by points of the set and pass to the limit. -/
theorem quantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u x : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} ≤ x ↔
      u ≤ ProbabilityTheory.cdf μ x := by
  have hne := quantile_set_nonempty μ hu
  have hbb := quantile_set_bddBelow μ hu
  constructor
  · intro hx
    -- Approximating sequence in the set, tending to `sInf S` from above.
    have hseq : ∀ n : ℕ, ∃ z ∈ {x : ℝ | u ≤ ProbabilityTheory.cdf μ x},
        z < sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} + ((n : ℝ) + 1)⁻¹ := by
      intro n
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      exact exists_lt_of_csInf_lt hne (by
      have hlt2 := lt_add_of_pos_right
        (sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x}) hpos
      linarith)
    choose z hzS hzlt using hseq
    have hQle : ∀ n, sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} ≤ z n :=
      fun n => csInf_le hbb (hzS n)
    have hupper : Filter.Tendsto
        (fun n : ℕ => sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} + ((n : ℝ) + 1)⁻¹)
        Filter.atTop
        (𝓝 (sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x})) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) := by
        apply tendsto_inv_atTop_zero.comp
        exact tendsto_atTop_add_const_right Filter.atTop 1
          (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using tendsto_const_nhds.add h1
    have hztend : Filter.Tendsto z Filter.atTop
        (𝓝 (sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x})) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hupper
        (fun n => hQle n)
        (fun n => (hzlt n).le)
    have hFtend : Filter.Tendsto (fun n => ProbabilityTheory.cdf μ (z n)) Filter.atTop
        (𝓝 (ProbabilityTheory.cdf μ
          (sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x}))) := by
      apply ((ProbabilityTheory.cdf μ).right_continuous
        (sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x})).tendsto.comp
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hztend
        (Filter.Eventually.of_forall (fun n => hQle n))
    have huF : u ≤ ProbabilityTheory.cdf μ
        (sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x}) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hFtend
        (Filter.Eventually.of_forall (fun n => hzS n))
    exact le_trans huF (ProbabilityTheory.monotone_cdf μ hx)
  · intro hx
    exact csInf_le hbb hx

/-- The quantile function `Q u := if u ∈ (0,1) then sInf {x | u ≤ F x} else 0`
is measurable, via preimages of `Iio t` (a rational-union computation). -/
theorem quantile_measurable (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (fun u : ℝ =>
      if u ∈ Set.Ioo (0 : ℝ) 1 then
        sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} else (0 : ℝ)) := by
  apply measurable_of_Iio
  intro t
  have hchar : ∀ u : ℝ,
      (if u ∈ Set.Ioo (0 : ℝ) 1 then
          sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} else (0 : ℝ)) < t ↔
        (u ∈ Set.Ioo (0 : ℝ) 1 ∧
          ∃ q : ℚ, (q : ℝ) < t ∧ u ≤ ProbabilityTheory.cdf μ q) ∨
        (u ∉ Set.Ioo (0 : ℝ) 1 ∧ (0 : ℝ) < t) := by
    intro u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · rw [if_pos hu]
      constructor
      · intro hlt
        left
        refine ⟨hu, ?_⟩
        obtain ⟨z, hzS, hzt⟩ :=
          exists_lt_of_csInf_lt (quantile_set_nonempty μ hu) hlt
        obtain ⟨q, hzq, hqt⟩ := exists_rat_btwn hzt
        exact ⟨q, hqt, le_trans hzS (ProbabilityTheory.monotone_cdf μ hzq.le)⟩
      · intro h
        rcases h with ⟨-, q, hqt, huq⟩ | ⟨hnu, -⟩
        · exact lt_of_le_of_lt
            (csInf_le (quantile_set_bddBelow μ hu) huq) hqt
        · exact absurd hu hnu
    · rw [if_neg hu]
      constructor
      · intro hlt
        exact Or.inr ⟨hu, hlt⟩
      · intro h
        rcases h with ⟨hu', -⟩ | ⟨-, ht0⟩
        · exact absurd hu' hu
        · exact ht0
  have hmeas_union : MeasurableSet (Set.Ioo (0 : ℝ) 1 ∩
      ⋃ q ∈ {q : ℚ | (q : ℝ) < t}, Set.Iic (ProbabilityTheory.cdf μ q)) := by
    apply MeasurableSet.inter measurableSet_Ioo
    apply MeasurableSet.biUnion
      (Set.countable_univ.mono (Set.subset_univ _))
    intro q _
    exact measurableSet_Iic
  by_cases ht0 : (0 : ℝ) < t
  · have hset : (fun u : ℝ =>
        if u ∈ Set.Ioo (0 : ℝ) 1 then
          sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} else (0 : ℝ)) ⁻¹' Set.Iio t =
      (Set.Ioo (0 : ℝ) 1 ∩
        ⋃ q ∈ {q : ℚ | (q : ℝ) < t}, Set.Iic (ProbabilityTheory.cdf μ q)) ∪
      (Set.Ioo (0 : ℝ) 1)ᶜ := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_inter_iff,
        Set.mem_iUnion, Set.mem_Iic, Set.mem_compl_iff]
      rw [hchar u]
      constructor
      · rintro (⟨hu, q, hqt, huq⟩ | ⟨hnu, -⟩)
        · exact Or.inl ⟨hu, q, hqt, huq⟩
        · exact Or.inr hnu
      · rintro (⟨hu, q, hqt, huq⟩ | hnu)
        · exact Or.inl ⟨hu, q, hqt, huq⟩
        · exact Or.inr ⟨hnu, ht0⟩
    rw [hset]
    exact MeasurableSet.union hmeas_union measurableSet_Ioo.compl
  · have hset : (fun u : ℝ =>
        if u ∈ Set.Ioo (0 : ℝ) 1 then
          sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} else (0 : ℝ)) ⁻¹' Set.Iio t =
      (Set.Ioo (0 : ℝ) 1 ∩
        ⋃ q ∈ {q : ℚ | (q : ℝ) < t}, Set.Iic (ProbabilityTheory.cdf μ q)) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_inter_iff,
        Set.mem_iUnion, Set.mem_Iic]
      rw [hchar u]
      constructor
      · rintro (⟨hu, q, hqt, huq⟩ | ⟨hnu, ht⟩)
        · exact ⟨hu, q, hqt, huq⟩
        · exact absurd ht ht0
      · rintro ⟨hu, q, hqt, huq⟩
        exact Or.inl ⟨hu, q, hqt, huq⟩
    rw [hset]
    exact hmeas_union

theorem _root_.solution
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ Q : ℝ → ℝ, Measurable Q ∧
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map Q = μ := by
  classical
  refine ⟨fun u : ℝ =>
      if u ∈ Set.Ioo (0 : ℝ) 1 then
        sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} else (0 : ℝ),
    quantile_measurable μ, ?_⟩
  apply MeasureTheory.Measure.ext_of_Iic
  intro x
  have hQm := quantile_measurable μ
  have hmap : ((volume.restrict (Set.Ioo (0 : ℝ) 1)).map
      (fun u : ℝ => if u ∈ Set.Ioo (0 : ℝ) 1 then
        sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} else (0 : ℝ))) (Set.Iic x)
      = volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (ProbabilityTheory.cdf μ x)) := by
    have hset : (fun u : ℝ => if u ∈ Set.Ioo (0 : ℝ) 1 then
          sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} else (0 : ℝ)) ⁻¹' Set.Iic x
        ∩ Set.Ioo (0 : ℝ) 1
        = Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (ProbabilityTheory.cdf μ x) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_preimage]
      constructor
      · intro ⟨hle, hu⟩
        rw [if_pos hu] at hle
        exact ⟨hu, (quantile_le_iff μ hu).mp hle⟩
      · intro ⟨hu, hle⟩
        refine ⟨?_, hu⟩
        rw [if_pos hu]
        exact (quantile_le_iff μ hu).mpr hle
    rw [MeasureTheory.Measure.map_apply hQm measurableSet_Iic,
      MeasureTheory.Measure.restrict_apply (hQm measurableSet_Iic), hset]
  rw [hmap]
  have hF0 : 0 ≤ ProbabilityTheory.cdf μ x := ProbabilityTheory.cdf_nonneg μ x
  have hF1 : ProbabilityTheory.cdf μ x ≤ 1 := ProbabilityTheory.cdf_le_one μ x
  have hvol : volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (ProbabilityTheory.cdf μ x))
      = ENNReal.ofReal (ProbabilityTheory.cdf μ x) := by
    by_cases hlt : ProbabilityTheory.cdf μ x < 1
    · have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (ProbabilityTheory.cdf μ x)
          = Set.Ioc (0 : ℝ) (ProbabilityTheory.cdf μ x) := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic, Set.mem_Ioc]
        constructor
        · intro ⟨⟨h0, _⟩, hux⟩; exact ⟨h0, hux⟩
        · intro ⟨h0, hux⟩; exact ⟨⟨h0, lt_of_le_of_lt hux hlt⟩, hux⟩
      rw [hset, Real.volume_Ioc]
      simp [sub_zero]
    · have h1 : ProbabilityTheory.cdf μ x = 1 := le_antisymm hF1 (not_lt.mp hlt)
      have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (ProbabilityTheory.cdf μ x)
          = Set.Ioo (0 : ℝ) 1 := by
        rw [h1]
        ext u
        simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iic]
        constructor
        · intro ⟨h, _⟩; exact h
        · intro ⟨h0, h1⟩; exact ⟨⟨h0, h1⟩, le_of_lt h1⟩
      rw [hset, h1, Real.volume_Ioo]
      simp
  rw [hvol, ProbabilityTheory.ofReal_cdf μ x]

end Levy
end Ch10
end Kyprianou
