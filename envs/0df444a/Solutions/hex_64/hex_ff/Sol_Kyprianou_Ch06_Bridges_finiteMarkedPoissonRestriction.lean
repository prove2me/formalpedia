-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.finiteMarkedPoissonRestriction
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:15:40.572735+00:00
-- url     : https://prove2.me/submissions/9fc68c07-4538-423d-b734-c816332a094c

import Theorems.hex_36.hex_a8.Thm_Kyprianou_Ch06_Bridges_finiteMarkedEpochCountIncrements
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Restrict
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Restrict an actual extended-count marked point process to a finite-intensity measurable mark region. Almost sure finite counts allow the original Chapter 6 Nat-valued Lemma 6.18 interface on this restriction, while preserving arbitrary measurable mark sets and disjoint rectangle laws. -/
theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : Measure E)
    (Z : Ω → NNReal → Option E) (B : Set E)
    (hB : MeasurableSet B) (hBfin : n B < ⊤)
    (hFinite : ∀ᵐ w ∂P, ∀ t : NNReal,
      {u : NNReal | 0 < u ∧ u ≤ t ∧ ∃ e, Z w u = some e ∧ e ∈ B}.Finite)
    (hMeas : ∀ t : NNReal, ∀ A : Set E, MeasurableSet A → n A < ⊤ →
      Measurable (fun w => ({u : NNReal | 0 < u ∧ u ≤ t ∧
        ∃ e, Z w u = some e ∧ e ∈ A}).ncard))
    (hRect : ∀ (k : Nat) (start stop : Fin k → NNReal)
      (A : Fin k → Set E) (counts : Fin k → Nat),
      (∀ i, start i ≤ stop i ∧ MeasurableSet (A i) ∧ n (A i) < ⊤) →
      (∀ i j : Fin k, i ≠ j → stop i ≤ start j ∨ stop j ≤ start i ∨
        Disjoint (A i) (A j)) →
      P {w | ∀ i : Fin k, ({u : NNReal | start i < u ∧ u ≤ stop i ∧
        ∃ e, Z w u = some e ∧ e ∈ A i}).encard = (counts i : ENat)} =
      ∏ i : Fin k, poissonMeasure ((stop i-start i)*(n (A i)).toNNReal) {counts i}) :
    Kyprianou.Ch06.IsMarkedPoissonPointProcess P (n.restrict B)
      (fun w t A => ({u : NNReal | 0 < u ∧ u ≤ t ∧
        ∃ e, Z w u = some e ∧ e ∈ A ∩ B}).ncard) := by
  classical
  let S (w : Ω) (t : NNReal) (A : Set E) : Set NNReal :=
    {u | 0 < u ∧ u ≤ t ∧ ∃ e, Z w u = some e ∧ e ∈ A ∩ B}
  have hsub (w : Ω) (t : NNReal) (A : Set E) :
      S w t A ⊆ {u | 0 < u ∧ u ≤ t ∧ ∃ e, Z w u = some e ∧ e ∈ B} := by
    rintro u ⟨hp,ht,e,he,ha,hb⟩
    exact ⟨hp,ht,e,he,hb⟩
  refine ⟨?_,?_,?_⟩
  · intro t A hA
    exact hMeas t (A ∩ B) (hA.inter hB)
      (lt_of_le_of_lt (measure_mono inter_subset_right) hBfin)
  · filter_upwards [hFinite] with w hw
    refine ⟨?_,?_,?_⟩
    · intro A
      have h0 : S w 0 A = ∅ := by
        ext u
        simp only [S,mem_ofPred_eq,mem_empty_iff_false,iff_false]
        exact fun h => (not_lt_of_ge h.2.1) h.1
      change (S w 0 A).ncard = 0
      rw [h0,ncard_empty]
    · intro t A C hAC
      have hEq : S w t (A ∪ C) = S w t A ∪ S w t C := by
        ext u
        constructor
        · rintro ⟨hp,ht,e,he,ha|hc,hb⟩
          · exact Or.inl ⟨hp,ht,e,he,ha,hb⟩
          · exact Or.inr ⟨hp,ht,e,he,hc,hb⟩
        · rintro (⟨hp,ht,e,he,ha,hb⟩ | ⟨hp,ht,e,he,hc,hb⟩)
          · exact ⟨hp,ht,e,he,Or.inl ha,hb⟩
          · exact ⟨hp,ht,e,he,Or.inr hc,hb⟩
      have hdis : Disjoint (S w t A) (S w t C) := by
        rw [Set.disjoint_left] at hAC ⊢
        rintro u ⟨_,_,e,he,ha,_⟩ ⟨_,_,f,hf,hc,_⟩
        have hef : e = f := Option.some.inj (he.symm.trans hf)
        exact hAC ha (hef ▸ hc)
      change (S w t (A ∪ C)).ncard = (S w t A).ncard + (S w t C).ncard
      rw [hEq,Set.ncard_union_eq hdis ((hw t).subset (hsub w t A))
        ((hw t).subset (hsub w t C))]
    · intro A s t hst
      apply ncard_le_ncard _ ((hw t).subset (hsub w t A))
      rintro u ⟨hp,hs,e,he,ha⟩
      exact ⟨hp,hs.trans hst,e,he,ha⟩
  · intro k start stop A counts hA hdis
    have hA' (i : Fin k) : start i ≤ stop i ∧ MeasurableSet (A i ∩ B) ∧
        n (A i ∩ B) < ⊤ :=
      ⟨(hA i).1,(hA i).2.1.inter hB,lt_of_le_of_lt (measure_mono inter_subset_right) hBfin⟩
    have hdis' (i j : Fin k) (hij : i ≠ j) :
        stop i ≤ start j ∨ stop j ≤ start i ∨ Disjoint (A i ∩ B) (A j ∩ B) := by
      rcases hdis i j hij with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (h.mono inter_subset_left inter_subset_left))
    have he : {w | ∀ i : Fin k, (S w (stop i) (A i)).ncard -
        (S w (start i) (A i)).ncard = counts i} =ᵐ[P]
        {w | ∀ i : Fin k, ({u : NNReal | start i < u ∧ u ≤ stop i ∧
          ∃ e, Z w u = some e ∧ e ∈ A i ∩ B}).encard = (counts i : ENat)} := by
      filter_upwards [hFinite] with w hw
      change (∀ i : Fin k, (S w (stop i) (A i)).ncard -
        (S w (start i) (A i)).ncard = counts i) =
        (∀ i : Fin k, ({u : NNReal | start i < u ∧ u ≤ stop i ∧
          ∃ e, Z w u = some e ∧ e ∈ A i ∩ B}).encard = (counts i : ENat))
      apply propext
      apply forall_congr' 
      intro i
      have hf := (hw (stop i)).subset (hsub w (stop i) (A i))
      have hrf : {u : NNReal | start i < u ∧ u ≤ stop i ∧
          ∃ e, Z w u = some e ∧ e ∈ A i ∩ B}.Finite :=
        hf.subset (fun u hu => ⟨zero_le.trans_lt hu.1,hu.2⟩)
      rw [Kyprianou.Ch06.Bridges.finiteMarkedEpochCountIncrements
        (Z w) (A i ∩ B) (start i) (stop i) (hA i).1 hf,← hrf.cast_ncard_eq]
      exact Nat.cast_inj.symm
    change P {w | ∀ i : Fin k, (S w (stop i) (A i)).ncard -
      (S w (start i) (A i)).ncard = counts i} = _
    rw [measure_congr he, hRect k start stop (fun i => A i ∩ B) counts hA' hdis']
    apply Finset.prod_congr rfl
    intro i _
    rw [Measure.restrict_apply (hA i).2.1]
