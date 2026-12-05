-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.fixed_largest_root_strict_upcrossing_probability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:14:19.367705+00:00
-- url     : https://prove2.me/submissions/669360ac-3270-4245-a9a2-a910f7c4bed0

import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_51.hex_cf.Thm_Kyprianou_Ch04_exercise46FixedStrictRootTransformV1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal
open AvramDividend.Classical Kyprianou.Ch03

/-- The Chapter 4 fixed-largest-root upcrossing transform, converted
into the actual event probability for crossing a strictly positive level. -/
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (A : SpectrallyNegativeLevy P F)
    (hNot : ¬ (∀ᵐ w ∂P, Antitone (fun t => A.X t w)))
    (c : ℝ) (hc : 0 < c) (hRoot : A.ψ c = 0)
    (hMax : ∀ β : ℝ, 0 ≤ β → A.ψ β = 0 → β ≤ c) :
    ∀ a : ℝ, 0 < a →
      P {w | ∃ t : ℝ≥0, 0 < t ∧ a < A.X t w} = ENNReal.ofReal (Real.exp (-c * a)) := by
  classical
  intro a ha
  let E : Set Ω := {w | ∃ t : ℝ≥0, 0 < t ∧ a < A.X t w}
  let τ := firstHittingTime A.X (Ioi a)
  obtain ⟨Q, hQc, hQd⟩ := exists_countable_dense ℝ≥0
  have hE : MeasurableSet E := by
    have he : E = ⋃ t ∈ Q ∩ Ioi (0 : ℝ≥0), {w | a < A.X t w} := by
      ext w
      simp only [E, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_Ioi]
      constructor
      · rintro ⟨t, ht, hX⟩
        have he : {s : ℝ≥0 | a < A.X s w} ∈ 𝓝[Ici t] t :=
          A.rightCont w t (Ioi_mem_nhds hX)
        have he' := nhdsWithin_mono t Ioi_subset_Ici_self he
        obtain ⟨u, htu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he'
        obtain ⟨s, hs, hts, hsu⟩ := hQd.exists_between htu
        exact ⟨s, ⟨hs, ht.trans hts⟩, hsub ⟨hts, hsu⟩⟩
      · rintro ⟨t, ⟨_, ht⟩, hX⟩
        exact ⟨t, ht, hX⟩
    rw [he]
    exact MeasurableSet.biUnion (hQc.mono inter_subset_left) fun t _ =>
      measurableSet_lt measurable_const (A.adapted.measurable)
  have ht (w : Ω) : τ w ≠ ⊤ ↔ w ∈ E := by
    constructor
    · intro hw
      by_contra hE'
      have he : {t : ℝ≥0 | 0 < t ∧ A.X t w ∈ Ioi a} = ∅ := by
        ext t
        simp only [mem_ofPred_eq, mem_Ioi, mem_empty_iff_false, iff_false]
        exact fun h => hE' ⟨t, h.1, h.2⟩
      apply hw
      change sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
        {t : ℝ≥0 | 0 < t ∧ A.X t w ∈ Ioi a}) = ⊤
      rw [he, image_empty, sInf_empty]
    · rintro ⟨t, ht, hx⟩
      have hh : τ w ≤ (t : WithTop ℝ≥0) :=
        sInf_le ⟨t, ⟨ht, hx⟩, rfl⟩
      exact (hh.trans_lt (WithTop.coe_lt_top t)).ne
  have hex := Kyprianou.Ch04.exercise46FixedStrictRootTransformV1 P F A hNot c hc hRoot hMax a ha.le
  have hw (w : Ω) : (if τ w = ⊤ then (0 : ℝ) else Real.exp (-(0 : ℝ) * (((τ w).untopD 0 : ℝ≥0) : ℝ))) =
      E.indicator (fun _ => (1 : ℝ)) w := by
    by_cases h : τ w = ⊤
    · have hn : w ∉ E := fun hh => (ht w).mpr hh h
      simp [h, hn]
    · simp [h, (ht w).mp h]
  have hInt : (∫ w, E.indicator (fun _ => (1 : ℝ)) w ∂P) = Real.exp (-c * a) :=
    (integral_congr_ae (ae_of_all P hw)).symm.trans hex
  rw [integral_indicator hE, setIntegral_const] at hInt
  have hm : (P E).toReal = Real.exp (-c * a) := by simpa [measureReal_def] using hInt
  exact (ENNReal.ofReal_toReal (measure_ne_top P E)).symm.trans (congrArg ENNReal.ofReal hm)
