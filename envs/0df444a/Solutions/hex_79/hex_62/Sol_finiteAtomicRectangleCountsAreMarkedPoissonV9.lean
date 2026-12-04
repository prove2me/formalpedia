-- Prove2me | solution 1 for finiteAtomicRectangleCountsAreMarkedPoissonV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:52:24.991948+00:00
-- url     : https://prove2.me/submissions/acc62742-421a-4e60-a81f-3110d988c93c

import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Set.Card
open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure E) [IsFiniteMeasure ν]
    (N : Ω → Measure (NNReal × E)) (S : Ω → Set (NNReal × E))
    (hM : Measurable N) (hp : ∀ w, ∀ a ∈ S w, 0 < a.1)
    (hf : ∀ w t, {a ∈ S w | a.1 ≤ t}.Finite)
    (hCount : ∀ w s t B, MeasurableSet B →
      N w (Ioc s t ×ˢ B) = ((S w ∩ (Ioc s t ×ˢ B)).ncard : ENNReal))
    (hRect : ∀ k : Nat, ∀ a b : Fin k → NNReal, ∀ B : Fin k → Set E, ∀ c : Fin k → Nat,
      (∀ i, a i ≤ b i ∧ MeasurableSet (B i)) →
      (∀ i j : Fin k, i ≠ j → b i ≤ a j ∨ b j ≤ a i ∨ Disjoint (B i) (B j)) →
      P {w | ∀ i, N w (Ioc (a i) (b i) ×ˢ B i) = (c i : ENNReal)} =
        ∏ i, poissonMeasure ((b i - a i) * (ν (B i)).toNNReal) {c i}) :
    IsMarkedPoissonPointProcess P ν (fun w t B => {a ∈ S w | a.1 ≤ t ∧ a.2 ∈ B}.ncard) := by
  classical
  let A (w : Ω) (t : NNReal) (B : Set E) := {a ∈ S w | a.1 ≤ t ∧ a.2 ∈ B}
  have hfin (w : Ω) (t : NNReal) (B : Set E) : (A w t B).Finite :=
    (hf w t).subset (fun a ha => ⟨ha.1,ha.2.1⟩)
  have hcum (w : Ω) (t : NNReal) (B : Set E) : A w t B = S w ∩ (Ioc 0 t ×ˢ B) := by
    ext a
    exact ⟨fun h => ⟨h.1,⟨hp w a h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1,h.2.1.2,h.2.2⟩⟩
  refine ⟨?_,?_,?_⟩
  · intro t B hB
    apply measurable_to_countable'
    intro k
    have hm : MeasurableSet {w | N w (Ioc 0 t ×ˢ B) = (k : ENNReal)} := ((Measure.measurable_coe (measurableSet_Ioc.prod hB)).comp hM)
      (measurableSet_singleton (k:ENNReal))
    convert hm using 1
    ext w
    change (A w t B).ncard = k ↔ N w (Ioc 0 t ×ˢ B) = (k:ENNReal)
    rw [hCount w 0 t B hB,hcum w t B,Nat.cast_inj]
  · exact Eventually.of_forall fun w => by
      refine ⟨?_,?_,?_⟩
      · intro B
        have e : A w 0 B = ∅ := eq_empty_iff_forall_notMem.mpr (fun a ha =>
          (not_le_of_gt (hp w a ha.1)) ha.2.1)
        change (A w 0 B).ncard = 0
        rw [e,ncard_empty]
      · intro t B D hd
        have e : A w t (B ∪ D) = A w t B ∪ A w t D := by
          ext a
          simp only [A,mem_setOf_eq,mem_union]
          tauto
        have hd' : Disjoint (A w t B) (A w t D) :=
          disjoint_left.mpr fun a hb hd' => disjoint_left.mp hd hb.2.2 hd'.2.2
        change (A w t (B ∪ D)).ncard = _
        rw [e,ncard_union_eq hd' (hfin ..) (hfin ..)]
      · intro B s t hs
        exact ncard_le_ncard (fun a ha => ⟨ha.1,ha.2.1.trans hs,ha.2.2⟩) (hfin w t B)
  · intro k a b B c hB hd
    rw [← hRect k a b B c (fun i => ⟨(hB i).1,(hB i).2.1⟩) hd]
    congr 1
    ext w
    apply forall_congr'
    intro i
    let R := S w ∩ (Ioc (a i) (b i) ×ˢ B i)
    have e : A w (b i) (B i) = A w (a i) (B i) ∪ R := by
      ext x
      constructor
      · intro hx
        by_cases hs : x.1 ≤ a i
        · exact Or.inl ⟨hx.1,hs,hx.2.2⟩
        · exact Or.inr ⟨hx.1,⟨lt_of_not_ge hs,hx.2.1⟩,hx.2.2⟩
      · rintro (hx|hx)
        · exact ⟨hx.1,hx.2.1.trans (hB i).1,hx.2.2⟩
        · exact ⟨hx.1,hx.2.1.2,hx.2.2⟩
    have dr : Disjoint (A w (a i) (B i)) R :=
      disjoint_left.mpr fun x hu hv => (not_le_of_gt hv.2.1.1) hu.2.1
    have fr : R.Finite := (hf w (b i)).subset (fun x hx => ⟨hx.1,hx.2.1.2⟩)
    change (A w (b i) (B i)).ncard - (A w (a i) (B i)).ncard = c i ↔
      N w (Ioc (a i) (b i) ×ˢ B i) = (c i : ENNReal)
    rw [e,ncard_union_eq dr (hfin ..) fr,Nat.add_sub_cancel_left,
      hCount w (a i) (b i) (B i) (hB i).2.1,Nat.cast_inj]
