-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.raw_measurable_immediate_strict_up
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:34:54.961246+00:00
-- url     : https://prove2.me/submissions/fadf6d64-015a-4391-aa9b-f9cece83c45e

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Mathlib.MeasureTheory.Constructions.Pi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch06

/-- Immediate strict positivity on continuous paths has a raw-product
measurable version by testing a countable dense set of probes. -/
theorem solution
    (S : Set ℝ≥0) (hS : S.Countable) (hD : Dense S) :
    ∃ A : Set (ℝ≥0 → ℝ), MeasurableSet A ∧
      ∀ f : ℝ≥0 → ℝ, Continuous f → (f ∈ A ↔
        ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ 0 < f t) := by
  letI : Countable S := hS.to_subtype
  let A : Set (ℝ≥0 → ℝ) :=
    {f | ∀ δ : S, 0 < δ.1 → ∃ t : S, 0 < t.1 ∧ t.1 < δ.1 ∧ 0 < f t.1}
  refine ⟨A, ?_, ?_⟩
  · have he : A = ⋂ δ : S, if 0 < δ.1 then
          ⋃ t : S, if 0 < t.1 ∧ t.1 < δ.1 then {f | 0 < f t.1} else ∅
        else univ := by
      ext f
      simp only [A, mem_setOf_eq, mem_iInter]
      apply forall_congr'
      intro δ
      by_cases hd : 0 < δ.1
      · simp only [hd, true_implies, if_true, mem_iUnion]
        apply exists_congr
        intro t
        by_cases ht : 0 < t.1 ∧ t.1 < δ.1 <;> simp only [← and_assoc, ht, true_and, if_true, if_false, false_and,
          mem_setOf_eq, mem_empty_iff_false]
      · simp [hd]
    rw [he]
    apply MeasurableSet.iInter
    intro δ
    split_ifs with hd
    · apply MeasurableSet.iUnion
      intro t
      split_ifs with ht
      · exact measurableSet_lt measurable_const (measurable_pi_apply t.1)
      · exact MeasurableSet.empty
    · exact MeasurableSet.univ
  · intro f hf
    constructor
    · intro h ε hε
      have hn : (Ioo (0 : ℝ≥0) ε).Nonempty := nonempty_Ioo.mpr hε
      obtain ⟨δ, hδ, hδS⟩ := hD.inter_open_nonempty _ isOpen_Ioo hn
      obtain ⟨t, htp, htd, hft⟩ := h ⟨δ, hδS⟩ hδ.1
      exact ⟨t.1, htp, htd.trans hδ.2, hft⟩
    · intro h δ hδ
      obtain ⟨t, ht, htδ, htF⟩ := h δ.1 hδ
      have hOpen : IsOpen (Ioo (0 : ℝ≥0) δ.1 ∩ f ⁻¹' Ioi 0) :=
        isOpen_Ioo.inter (isOpen_Ioi.preimage hf)
      obtain ⟨u, hu, hUS⟩ :=
        hD.inter_open_nonempty _ hOpen ⟨t, ⟨⟨ht, htδ⟩, htF⟩⟩
      exact ⟨⟨u, hUS⟩, hu.1.1, hu.1.2, hu.2⟩
