-- Prove2me | solution 1 for firstLethalAtomMeasurableFromBoundedWindowHitTestsV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T11:55:10.22195+00:00
-- url     : https://prove2.me/submissions/09a08bc9-f25b-49a5-9a9a-dbbb982dd691

import Theorems.hex_9e.hex_b4.Thm_excursionSomeMeasurableEmbeddingV9
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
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
