-- Prove2me | solution 1 for MalleableSched.pseudoforest_orientation
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T16:09:01.159008+00:00
-- url     : https://prove2.me/submissions/85fbb4f6-7904-472e-8655-5372ef63f05d

import Mathlib
import Definitions.hex_10.hex_a3.Def_MalleableSched_Pseudoforest

open MalleableSched

lemma msp_out {V : Type*} (e : Sym2 V) : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e

lemma msp_hall {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : IsPseudoforestGraph G) (F : Finset G.edgeSet) :
    F.card ≤ (F.biUnion (fun e => Finset.univ.filter (· ∈ e.val))).card := by
  set s := F.biUnion (fun e => Finset.univ.filter (· ∈ e.val)) with hs
  have h := hG s
  let φ : G.edgeSet × Bool → V × V :=
    fun x => if x.2 then Quot.out x.1.val else (Quot.out x.1.val).swap
  have hadj : ∀ e : G.edgeSet, G.Adj (Quot.out e.val).1 (Quot.out e.val).2 := by
    intro e
    have := e.2
    rw [← msp_out e.val, SimpleGraph.mem_edgeSet] at this
    exact this
  have hmem : ∀ e ∈ F, (Quot.out e.val).1 ∈ s ∧ (Quot.out e.val).2 ∈ s := by
    intro e he
    refine ⟨Finset.mem_biUnion.2 ⟨e, he, ?_⟩, Finset.mem_biUnion.2 ⟨e, he, ?_⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := Sym2.mem_mk_left (Quot.out e.val).1 (Quot.out e.val).2
      rwa [msp_out] at this
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := Sym2.mem_mk_right (Quot.out e.val).1 (Quot.out e.val).2
      rwa [msp_out] at this
  have hmaps : ∀ x ∈ F ×ˢ (Finset.univ : Finset Bool),
      φ x ∈ (s ×ˢ s).filter (fun p => G.Adj p.1 p.2) := by
    rintro ⟨e, b⟩ hx
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at hx
    obtain ⟨h1, h2⟩ := hmem e hx
    cases b
    · simp only [φ, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_product,
        Prod.fst_swap, Prod.snd_swap]
      exact ⟨⟨h2, h1⟩, (hadj e).symm⟩
    · simp only [φ, ↓reduceIte, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨h1, h2⟩, hadj e⟩
  have hinj : Set.InjOn φ ↑(F ×ˢ (Finset.univ : Finset Bool)) := by
    rintro ⟨e, b⟩ - ⟨e', b'⟩ - hφ
    have key : ∀ e e' : G.edgeSet, Quot.out e.val = (Quot.out e'.val).swap → False := by
      intro e e' hq
      have : e.val = e'.val := by
        rw [← msp_out e.val, ← msp_out e'.val, hq]; exact Sym2.eq_swap
      have h3 : Quot.out e.val = Quot.out e'.val := by rw [this]
      rw [h3] at hq
      have h4 : (Quot.out e'.val).1 = (Quot.out e'.val).2 := by
        have := congrArg Prod.fst hq; simpa using this
      exact (hadj e').ne h4
    have same : ∀ e e' : G.edgeSet, Quot.out e.val = Quot.out e'.val → e = e' := by
      intro e e' hq
      apply Subtype.ext
      rw [← msp_out e.val, ← msp_out e'.val, hq]
    cases b <;> cases b' <;> simp only [φ, Bool.false_eq_true, ↓reduceIte] at hφ
    · have := same e e' (by simpa using congrArg Prod.swap hφ); simp [this]
    · exact (key e' e (by rw [← hφ])).elim
    · exact (key e e' hφ).elim
    · simp [same e e' hφ]
  have := Finset.card_le_card_of_injOn φ hmaps hinj
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool] at this
  omega

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsPseudoforestGraph G) :
    ∃ D : V → V → Prop, IsOrientationInDegLeOne G D := by
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun e : G.edgeSet => Finset.univ.filter (· ∈ e.val))).1 (msp_hall G hG)
  have hft' : ∀ e, f e ∈ e.val := fun e => by simpa using hft e
  refine ⟨fun u v => ∃ h : G.Adj u v, f ⟨s(u, v), h⟩ = v, ?_, ?_⟩
  · intro u v h
    have huv := G.ne_of_adj h
    have heq : (⟨s(v, u), h.symm⟩ : G.edgeSet) = ⟨s(u, v), h⟩ := Subtype.ext Sym2.eq_swap
    have hm := hft' ⟨s(u, v), h⟩
    simp only [Sym2.mem_iff] at hm
    constructor
    · rintro ⟨_, hv⟩ ⟨_, hu⟩
      rw [heq] at hu; exact huv (hu.symm.trans hv)
    · intro hn
      refine ⟨h, ?_⟩
      rcases hm with hm | hm
      · exact absurd ⟨h.symm, by rw [heq]; exact hm⟩ hn
      · exact hm
  · rintro v u ⟨_, h1, e1⟩ u' ⟨_, h2, e2⟩
    have := hf (e1.trans e2.symm)
    have := congrArg Subtype.val this
    exact Sym2.congr_left.1 this
