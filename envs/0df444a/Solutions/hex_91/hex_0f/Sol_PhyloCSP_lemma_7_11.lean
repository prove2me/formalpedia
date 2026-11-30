-- Prove2me | solution 1 for PhyloCSP.lemma_7_11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:53:58.665192+00:00
-- url     : https://prove2.me/submissions/de80b372-aa53-408a-a454-39d64b00d970

import Mathlib
import Definitions.hex_ec.hex_b1.Def_PhyloCSP_Pattern
import Definitions.hex_a8.hex_24.Def_PhyloCSP_IsConvexOrder

set_option autoImplicit false

namespace PhyloCSP.L711Aux

theorem distinct_of_true {X : Type} {C : X → X → X → Bool} (hT : IsTreeRel C) {x y z : X}
    (h : C x y z = true) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_⟩ <;> intro he
  · have := hT.2.2.2 x y z (Or.inl he); simp_all
  · have := hT.2.2.2 x y z (Or.inr (Or.inl he)); simp_all
  · have := hT.2.2.2 x y z (Or.inr (Or.inr he)); simp_all

/-- If `z | ab` and `x` lies in the cluster of `a, b` with `x ≠ z, b`, then `z | xb`. -/
theorem key {X : Type} {C : X → X → X → Bool} (hT : IsTreeRel C) {z a b x : X}
    (h : C z a b = true) (hx : x ∈ clusterSet C a b) (hxz : x ≠ z) (hxb : x ≠ b) :
    C z x b = true := by
  obtain ⟨hza, hzb, hab⟩ := distinct_of_true hT h
  rcases hx with hx | hx | hx
  · subst hx; exact h
  · exact absurd hx hxb
  · by_cases hxa : x = a
    · subst hxa; exact h
    · rcases hT.2.2.1 z a b x ⟨hza, hzb, Ne.symm hxz, hab, Ne.symm hxa, Ne.symm hxb⟩ h with h1 | h1
      · exact h1
      · simp [hx] at h1

theorem conv_tri {X : Type} {C : X → X → X → Bool} (hT : IsTreeRel C) {z a b x y : X}
    (h : C z a b = true) (hx : x ∈ clusterSet C a b) (hy : y ∈ clusterSet C a b)
    (hxz : x ≠ z) (hyz : y ≠ z) (hxy : x ≠ y) : C z x y = true := by
  by_cases hxb : x = b
  · subst hxb
    have h1 := key hT h hy hyz (Ne.symm hxy)
    exact (hT.1 z y x ⟨Ne.symm hyz, Ne.symm hxz, Ne.symm hxy⟩).1 h1
  by_cases hyb : y = b
  · subst hyb; exact key hT h hx hxz hxy
  have hzb : z ≠ b := (distinct_of_true hT h).2.1
  have h1 := key hT h hx hxz hxb
  have h2 := key hT h hy hyz hyb
  have h1' : C z b x = true := (hT.1 z x b ⟨Ne.symm hxz, hzb, hxb⟩).1 h1
  have h2' : C z b y = true := (hT.1 z y b ⟨Ne.symm hyz, hzb, hyb⟩).1 h2
  rcases hT.2.2.1 z b x y ⟨hzb, Ne.symm hxz, Ne.symm hyz, Ne.symm hxb, Ne.symm hyb, hxy⟩ h1'
    with h3 | h3
  · exact (hT.1 z y x ⟨Ne.symm hyz, Ne.symm hxz, Ne.symm hxy⟩).1 h3
  rcases hT.2.2.1 z b y x ⟨hzb, Ne.symm hyz, Ne.symm hxz, Ne.symm hyb, Ne.symm hxb,
    Ne.symm hxy⟩ h2' with h4 | h4
  · exact h4
  exfalso
  have e1 : C x y b = true := (hT.1 x b y ⟨hxb, hxy, Ne.symm hyb⟩).1 h4
  have e2 : C y x b = true := (hT.1 y b x ⟨hyb, Ne.symm hxy, Ne.symm hxb⟩).1 h3
  exact (hT.2.1 x y b ⟨hxy, hxb, hyb⟩).2.1 ⟨e1, e2⟩

end PhyloCSP.L711Aux

open PhyloCSP PhyloCSP.L711Aux in
theorem solution {X : Type} [Finite X] (T : Pattern X) (lt : X → X → Prop)
    [IsStrictTotalOrder X lt] :
    IsConvexOrder T.1 lt ↔
      ∀ a b c : X, a ≠ b → a ≠ c → b ≠ c → T.1 a b c = true → ¬ Between lt a b c := by
  have irr : ∀ u : X, ¬ lt u u := fun u => irrefl u
  constructor
  · intro hc a b c hab hac hbc habc hbet
    have hb : b ∈ clusterSet T.1 b c := Or.inl rfl
    have hc' : c ∈ clusterSet T.1 b c := Or.inr (Or.inl rfl)
    have key : a ∈ clusterSet T.1 b c := by
      rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hc b c hbc b hb c hc' a h1 h2
      · exact hc b c hbc c hc' b hb a h1 h2
    rcases key with h | h | h
    · exact hab h
    · exact hac h
    · simp [habc] at h
  · intro hn a b hab x hx y hy z hxz hzy
    by_contra hz
    have hza : z ≠ a := fun e => hz (Or.inl e)
    have hzb : z ≠ b := fun e => hz (Or.inr (Or.inl e))
    have hC : T.1 z a b = true := by
      by_contra h'
      exact hz (Or.inr (Or.inr (by simpa using h')))
    have hxz' : x ≠ z := fun e => irr x (e ▸ hxz)
    have hyz' : y ≠ z := fun e => irr y (e ▸ hzy)
    have hxy : x ≠ y := fun e => irr x (by
      have := _root_.trans hxz hzy; rwa [← e] at this)
    have := conv_tri T.2 hC hx hy hxz' hyz' hxy
    exact hn z x y (Ne.symm hxz') (Ne.symm hyz') hxy this (Or.inl ⟨hxz, hzy⟩)
