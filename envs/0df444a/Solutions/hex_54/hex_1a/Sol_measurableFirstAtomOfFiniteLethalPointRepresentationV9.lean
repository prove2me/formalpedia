-- Prove2me | solution 1 for measurableFirstAtomOfFiniteLethalPointRepresentationV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:58:30.85539+00:00
-- url     : https://prove2.me/submissions/9d55b491-f867-4550-bdb5-f9591e3f418c

import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
open MeasureTheory Set Filter Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem firstLocallyFiniteMarkDetectedByCountableRacesV9
    {E : Type} (S : Set (NNReal × E))
    (hf : ∀ t : NNReal, {a ∈ S | a.1 ≤ t}.Finite)
    (hi : ∀ a ∈ S, ∀ b ∈ S, a.1 = b.1 → a = b)
    (a : NNReal × E) (ha : a ∈ S) (hmin : ∀ b ∈ S, a.1 ≤ b.1)
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal, (t : WithTop NNReal) < l →
      ∃ k : Nat, t ≤ v k ∧ (v k : WithTop NNReal) < l) (B : Set E) :
    a.2 ∈ B ↔ ∃ k : Nat,
      (∃ b ∈ S, b.1 ≤ v k ∧ b.2 ∈ B) ∧
      ¬ (∃ b ∈ S, b.1 ≤ v k ∧ b.2 ∉ B) := by
  classical
  constructor
  · intro haB
    by_cases h : ∃ b ∈ S, b.2 ∉ B
    · obtain ⟨p,hp,hpB⟩ := h
      let W : Set (NNReal × E) := {b ∈ S | b.1 ≤ p.1 ∧ b.2 ∉ B}
      have hfW : W.Finite := (hf p.1).subset (fun b hb => ⟨hb.1,hb.2.1⟩)
      have hn : W.Nonempty := ⟨p,hp,le_rfl,hpB⟩
      have ex : ∃ x ∈ W, ∀ y ∈ W, x.1 ≤ y.1 := by
        have nW : hfW.toFinset.Nonempty := ⟨p,hfW.mem_toFinset.mpr ⟨hp,le_rfl,hpB⟩⟩
        simpa only [hfW.mem_toFinset] using hfW.toFinset.exists_min_image Prod.fst nW
      obtain ⟨c,hc,hl⟩ := ex
      have hlt : a.1 < c.1 := lt_of_le_of_ne (hmin c hc.1) (by
        intro he
        have e := hi a ha c hc.1 he
        exact hc.2.2 (e ▸ haB))
      obtain ⟨k,hak,hkc⟩ := hv a.1 (c.1 : WithTop NNReal) (WithTop.coe_lt_coe.mpr hlt)
      refine ⟨k,⟨a,ha,hak,haB⟩,?_⟩
      rintro ⟨b,hb,hbk,hbB⟩
      have hbc : b.1 < c.1 := hbk.trans_lt (WithTop.coe_lt_coe.mp hkc)
      exact (not_le_of_gt hbc) (hl b ⟨hb,hbc.le.trans hc.2.1,hbB⟩)
    · obtain ⟨k,hk,_⟩ := hv a.1 ⊤ (WithTop.coe_lt_top _)
      exact ⟨k,⟨a,ha,hk,haB⟩, fun ⟨b,hb,_,hB⟩ => h ⟨b,hb,hB⟩⟩
  · rintro ⟨k,⟨b,hb,hbtime,_⟩,hn⟩
    by_contra haB
    exact hn ⟨a,ha,(hmin b hb).trans hbtime,haB⟩


private theorem firstLethalAtomMeasurableFromBoundedWindowHitTestsV9
    {Ω : Type} [MeasurableSpace Ω] (S : Ω → Set (NNReal × ExcursionMarkV2))
    (first : Ω → Option (NNReal × ExcursionMarkV2))
    (v : Nat → NNReal)
    (hHit : ∀ t : NNReal, ∀ B : Set ExcursionMarkV2, MeasurableSet B →
      MeasurableSet {w | ∃ a ∈ S w, a.1 ≤ t ∧ a.2 ∈ B})
    (hEmpty : ∀ w, first w = none ↔ S w = ∅)
    (hFirst : ∀ w a, first w = some a → a ∈ S w ∧ ∀ b ∈ S w, a.1 ≤ b.1)
    (hRace : ∀ w a, first w = some a → ∀ B : Set ExcursionMarkV2,
      a.2 ∈ B ↔ ∃ k : Nat, (∃ b ∈ S w, b.1 ≤ v k ∧ b.2 ∈ B) ∧
        ¬ (∃ b ∈ S w, b.1 ≤ v k ∧ b.2 ∉ B)) :
    Measurable (fun w => match first w with | none => (⊤ : WithTop NNReal)
                                            | some a => (a.1 : WithTop NNReal)) ∧
    Measurable (fun w => (first w).map Prod.snd) := by
  classical
  let hit (t : NNReal) (B : Set ExcursionMarkV2) : Set Ω :=
    {w | ∃ a ∈ S w, a.1 ≤ t ∧ a.2 ∈ B}
  let T (w : Ω) : WithTop NNReal := match first w with | none => ⊤ | some a => a.1
  let M (w : Ω) := (first w).map Prod.snd
  have hT (t : NNReal) : T ⁻¹' Ioi (t : WithTop NNReal) = (hit t univ)ᶜ := by
    ext w
    change (t : WithTop NNReal) < T w ↔ ¬∃ a ∈ S w, a.1 ≤ t ∧ a.2 ∈ univ
    cases H : first w with
    | none =>
      simp [T,H,(hEmpty w).mp H]
      exact WithTop.coe_lt_top t
    | some a =>
      obtain ⟨ha,hl⟩ := hFirst w a H
      simp only [T,H,WithTop.coe_lt_coe,Set.mem_univ,and_true]
      constructor
      · rintro h ⟨b,hb,hbt⟩
        exact (not_le_of_gt h) ((hl b hb).trans hbt)
      · contrapose!
        exact fun h => ⟨a,ha,h⟩
  have hM (B : Set ExcursionMarkV2) (hB : MeasurableSet B) :
      MeasurableSet (M ⁻¹' (Option.some '' B)) := by
    have e : M ⁻¹' (Option.some '' B) =
        ⋃ k : Nat, (hit (v k) B) ∩ (hit (v k) Bᶜ)ᶜ := by
      ext w
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_compl_iff,hit,mem_setOf_eq]
      cases H : first w with
      | none => simp [M,H,(hEmpty w).mp H]
      | some a => simpa [M,H] using hRace w a H B
    rw [e]
    exact MeasurableSet.iUnion fun k => (hHit _ _ hB).inter (hHit _ _ hB.compl).compl
  refine ⟨?_,?_⟩
  · change Measurable T
    apply measurable_of_Ioi
    intro x
    by_cases hx : x = ⊤
    · simp [hx]
    · obtain ⟨t,rfl⟩ := WithTop.ne_top_iff_exists.mp hx
      rw [hT]
      exact (hHit t univ MeasurableSet.univ).compl
  · change Measurable M
    have hgood (C : Set (Option ExcursionMarkV2)) (hC : MeasurableSet C) (hn : none ∉ C) :
        MeasurableSet (M ⁻¹' C) := by
      have hB := excursionSomeMeasurableEmbeddingV9.measurable hC
      have e : C = Option.some '' (Option.some ⁻¹' C) := by
        ext x
        cases x <;> simp [hn]
      rw [e]
      exact hM _ hB
    intro C hC
    by_cases h : none ∈ C
    · have hm := (hgood Cᶜ hC.compl (by simpa using h)).compl
      simpa only [preimage_compl,compl_compl] using hm
    · exact hgood C hC h


theorem solution
    {Ω : Type} [MeasurableSpace Ω] (S : Ω → Set (NNReal × ExcursionMarkV2))
    (hf : ∀ w t, {a ∈ S w | a.1 ≤ t}.Finite)
    (hi : ∀ w, ∀ a ∈ S w, ∀ b ∈ S w, a.1 = b.1 → a = b)
    (hHit : ∀ t : NNReal, ∀ B : Set ExcursionMarkV2, MeasurableSet B →
      MeasurableSet {w | ∃ a ∈ S w, a.1 ≤ t ∧ a.2 ∈ B})
    (v : Nat → NNReal) (hv : ∀ t : NNReal, ∀ l : WithTop NNReal,
      (t : WithTop NNReal) < l → ∃ k, t ≤ v k ∧ (v k : WithTop NNReal) < l) :
    ∃ F : Ω → Option (NNReal × ExcursionMarkV2),
      (∀ w, F w = none ↔ S w = ∅) ∧
      (∀ w a, F w = some a → a ∈ S w ∧ ∀ b ∈ S w, a.1 ≤ b.1) ∧
      Measurable (fun w => match F w with | none => (⊤:WithTop NNReal) | some a => (a.1:WithTop NNReal)) ∧
      Measurable (fun w => (F w).map Prod.snd) := by
  classical
  have ex (w : Ω) (hs : (S w).Nonempty) : ∃ a ∈ S w, ∀ b ∈ S w, a.1 ≤ b.1 := by
    obtain ⟨p,hp⟩ := hs
    let U := {a ∈ S w | a.1 ≤ p.1}
    have fu : U.Finite := hf w p.1
    have hn : fu.toFinset.Nonempty := ⟨p,fu.mem_toFinset.mpr ⟨hp,le_rfl⟩⟩
    have e : ∃ x ∈ U, ∀ y ∈ U, x.1 ≤ y.1 := by
      simpa only [fu.mem_toFinset] using fu.toFinset.exists_min_image Prod.fst hn
    obtain ⟨a,ha,hm⟩ := e
    refine ⟨a,ha.1,fun b hb => ?_⟩
    by_cases hb' : b.1 ≤ p.1
    · exact hm b ⟨hb,hb'⟩
    · exact ha.2.trans (le_of_not_ge hb')
  let F (w : Ω) := if h : (S w).Nonempty then some (ex w h).choose else none
  have h0 (w : Ω) : F w = none ↔ S w = ∅ := by
    by_cases hs : (S w).Nonempty
    · simp [F,hs,hs.ne_empty]
    · simp [F,hs,not_nonempty_iff_eq_empty.mp hs]
  have h1 (w : Ω) (a : NNReal × ExcursionMarkV2) (h : F w = some a) : a ∈ S w ∧ ∀ b ∈ S w, a.1 ≤ b.1 := by
    by_cases hs : (S w).Nonempty
    · have eq : (ex w hs).choose = a := Option.some.inj (by simpa only [F,dif_pos hs] using h)
      exact eq ▸ (ex w hs).choose_spec
    · simp [F,hs] at h
  have hr (w a) (h : F w = some a) (B : Set ExcursionMarkV2) :=
    firstLocallyFiniteMarkDetectedByCountableRacesV9 (S w) (hf w) (hi w) a (h1 w a h).1 (h1 w a h).2 v hv B
  exact ⟨F,h0,h1,firstLethalAtomMeasurableFromBoundedWindowHitTestsV9 S F v hHit h0 h1 hr⟩
