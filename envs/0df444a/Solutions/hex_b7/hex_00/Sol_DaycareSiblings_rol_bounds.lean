-- Prove2me | solution 1 for DaycareSiblings.rol_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:10:58.524369+00:00
-- url     : https://prove2.me/submissions/90e947ee-d397-40c4-952b-50e3696a92cd

import Mathlib
import Definitions.hex_6d.hex_2e.Def_DaycareSiblings_RandomUtility
import Definitions.hex_df.hex_8c.Def_DaycareSiblings_UtilityModel
import Definitions.hex_a5.hex_14.Def_DaycareSiblings_Reports

open MeasureTheory ProbabilityTheory DaycareSiblings

lemma rankedAbove_mem_left {D : Type*} {L : List D} {d d' : D} (h : RankedAbove L d d') : d ∈ L := by
  obtain ⟨i, j, _, hi, _⟩ := h
  exact List.mem_of_getElem? hi

lemma rankedAbove_mem_right {D : Type*} {L : List D} {d d' : D} (h : RankedAbove L d d') : d' ∈ L := by
  obtain ⟨i, j, _, _, hj⟩ := h
  exact List.mem_of_getElem? hj

lemma rankedAbove_ne {D : Type*} {L : List D} (hL : L.Nodup) {d d' : D} (h : RankedAbove L d d') :
    d ≠ d' := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  rintro rfl
  rw [List.getElem?_eq_some_iff] at hi hj
  obtain ⟨hi', hi⟩ := hi
  obtain ⟨hj', hj⟩ := hj
  have := (List.Nodup.getElem_inj_iff hL).1 (hi.trans hj.symm)
  omega

theorem solution {Ω D : Type*} [MeasurableSpace Ω] [Fintype D] [DecidableEq D]
    {k : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : Params D k) (E : Environment D) (fam : TwoChildFamily D k E) (licensed : Set D)
    (ν : Ω → Fin 2 → ℝ) (hνmeas : Measurable ν) (hνlaw : P.map ν = stdNormal2)
    (L₁ L₂ : Ω → List D)
    (hL₁ : @Measurable Ω (List D) _ ⊤ L₁) (hL₂ : @Measurable Ω (List D) _ ⊤ L₂)
    (hROL : ∀ ω, IsROL licensed (L₁ ω) ∧ IsROL licensed (L₂ ω))
    (hA3 : ∀ ω, Assumption3 (childNetUtility θ E fam.hh fam.child₁ (ν ω)) (L₁ ω) ∧
      Assumption3 (childNetUtility θ E fam.hh fam.child₂ (ν ω)) (L₂ ω))
    (d d' : D) :
    P {ω | RankedAbove (L₁ ω) d d' ∧ RankedAbove (L₂ ω) d d'} ≤
      P {ω | childNetUtility θ E fam.hh fam.child₁ (ν ω) d' ≤
              childNetUtility θ E fam.hh fam.child₁ (ν ω) d ∧
            childNetUtility θ E fam.hh fam.child₂ (ν ω) d' ≤
              childNetUtility θ E fam.hh fam.child₂ (ν ω) d} ∧
    ((d ≠ d' → d ∈ licensed → d' ∈ licensed →
        P {ω | childNetUtility θ E fam.hh fam.child₁ (ν ω) d =
            childNetUtility θ E fam.hh fam.child₁ (ν ω) d' ∧
          childNetUtility θ E fam.hh fam.child₂ (ν ω) d' ≤
            childNetUtility θ E fam.hh fam.child₂ (ν ω) d} = 0 ∧
        P {ω | childNetUtility θ E fam.hh fam.child₂ (ν ω) d =
            childNetUtility θ E fam.hh fam.child₂ (ν ω) d' ∧
          childNetUtility θ E fam.hh fam.child₁ (ν ω) d' ≤
            childNetUtility θ E fam.hh fam.child₁ (ν ω) d} = 0) →
      P {ω | childNetUtility θ E fam.hh fam.child₁ (ν ω) d' ≤
              childNetUtility θ E fam.hh fam.child₁ (ν ω) d ∧
            childNetUtility θ E fam.hh fam.child₂ (ν ω) d' ≤
              childNetUtility θ E fam.hh fam.child₂ (ν ω) d} ≤
        1 - P {ω | RankedAbove (L₁ ω) d' d ∨ RankedAbove (L₂ ω) d' d}) := by
  set w₁ := fun ω => childNetUtility θ E fam.hh fam.child₁ (ν ω) with hw₁
  set w₂ := fun ω => childNetUtility θ E fam.hh fam.child₂ (ν ω) with hw₂
  refine ⟨measure_mono fun ω hω => ⟨(hA3 ω).1 d d' hω.1, (hA3 ω).2 d d' hω.2⟩, fun hnull => ?_⟩
  set A := {ω | w₁ ω d' ≤ w₁ ω d ∧ w₂ ω d' ≤ w₂ ω d} with hA
  set B := {ω | RankedAbove (L₁ ω) d' d ∨ RankedAbove (L₂ ω) d' d} with hB
  have hBm : MeasurableSet B := by
    have h1 : MeasurableSet (L₁ ⁻¹' {L | RankedAbove L d' d}) :=
      hL₁ (MeasurableSpace.measurableSet_top)
    have h2 : MeasurableSet (L₂ ⁻¹' {L | RankedAbove L d' d}) :=
      hL₂ (MeasurableSpace.measurableSet_top)
    exact h1.union h2
  have hAB : P (A ∩ B) = 0 := by
    by_cases hpre : d ≠ d' ∧ d ∈ licensed ∧ d' ∈ licensed
    · obtain ⟨n1, n2⟩ := hnull hpre.1 hpre.2.1 hpre.2.2
      apply measure_mono_null _ (measure_union_null n1 n2)
      rintro ω ⟨⟨ha1, ha2⟩, hb | hb⟩
      · left
        exact ⟨le_antisymm ((hA3 ω).1 d' d hb) ha1, ha2⟩
      · right
        exact ⟨le_antisymm ((hA3 ω).2 d' d hb) ha2, ha1⟩
    · apply measure_mono_null _ measure_empty
      rintro ω ⟨_, hb⟩
      apply hpre
      rcases hb with hb | hb
      · exact ⟨(rankedAbove_ne (hROL ω).1.1 hb).symm, (hROL ω).1.2.1 _ (rankedAbove_mem_right hb),
          (hROL ω).1.2.1 _ (rankedAbove_mem_left hb)⟩
      · exact ⟨(rankedAbove_ne (hROL ω).2.1 hb).symm, (hROL ω).2.2.1 _ (rankedAbove_mem_right hb),
          (hROL ω).2.2.1 _ (rankedAbove_mem_left hb)⟩
  calc P A ≤ P (A ∩ B) + P (A \ B) := measure_le_inter_add_sdiff P A B
    _ ≤ 0 + P Bᶜ := by
        rw [hAB]
        gcongr
        exact fun ω h => h.2
    _ = 1 - P B := by rw [zero_add, prob_compl_eq_one_sub hBm]
