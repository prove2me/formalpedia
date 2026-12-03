-- Prove2me | solution 1 for MinCostMaj.lemma_basic_2_absorption
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:13:30.278305+00:00
-- url     : https://prove2.me/submissions/3a04e866-6d73-43b1-8f2c-b8e8bea87ae4

import Definitions.hex_46.hex_74.Def_MinCostMaj_BinPol

set_option autoImplicit false

open MinCostMaj

private theorem path_facts {V D : Type*} (I : BinInst V D)
    (hAC : I.IsArcConsistent) (f : V → D → D → D)
    (hf : I.IsConsCommBinPol f) :
    ∀ {x y : V} {l : List (Set (D × D) × V)}, IsPat I.rels x l y →
      (∀ a ∈ I.pot x, ∃ b ∈ I.pot y, Connects a l b) ∧
      (∀ b ∈ I.pot y, ∃ a ∈ I.pot x, Connects a l b) ∧
      (∀ a b a' b', Connects a l b → Connects a' l b' →
        Connects (f x a a') l (f y b b')) := by
  intro x y l
  induction l generalizing x with
  | nil =>
    intro hp
    have hxy : x = y := hp
    subst x
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      exact ⟨a, ha, rfl⟩
    · intro b hb
      exact ⟨b, hb, rfl⟩
    · intro a b a' b' h1 h2
      change a = b at h1
      change a' = b' at h2
      subst a
      subst a'
      rfl
  | cons step tail ih =>
    rcases step with ⟨R, z⟩
    intro hp
    rcases hp with ⟨hR, hrest⟩
    obtain ⟨hfwd, hback, hpol⟩ := ih hrest
    obtain ⟨hproj1, hproj2⟩ := hAC.2 x z R hR
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      have ha' : a ∈ Prod.fst '' R := by rwa [hproj1]
      obtain ⟨⟨a0, c⟩, hr, he⟩ := ha'
      change a0 = a at he
      subst a0
      have hc : c ∈ I.pot z := by
        rw [← hproj2]
        exact ⟨(a, c), hr, rfl⟩
      obtain ⟨b, hb, hcb⟩ := hfwd c hc
      exact ⟨b, hb, c, hr, hcb⟩
    · intro b hb
      obtain ⟨c, hc, hcb⟩ := hback b hb
      have hc' : c ∈ Prod.snd '' R := by rwa [hproj2]
      obtain ⟨⟨a, c0⟩, hr, he⟩ := hc'
      change c0 = c at he
      subst c0
      have ha : a ∈ I.pot x := by
        rw [← hproj1]
        exact ⟨(a, c), hr, rfl⟩
      exact ⟨a, ha, c, hr, hcb⟩
    · intro a b a' b' h1 h2
      rcases h1 with ⟨c, hac, hcb⟩
      rcases h2 with ⟨c', ha'c', hc'b'⟩
      exact ⟨f z c c', hf.2 x z R hR a c a' c' hac ha'c',
        hpol c b c' b' hcb hc'b'⟩

theorem solution {V D : Type*} [Finite V] [Finite D] (I : BinInst V D)
    (hS : I.IsSymm) (hAC : I.IsArcConsistent) (f : V → D → D → D)
    (hf : I.IsConsCommBinPol f) :
    (∀ x (B C : Set D), I.TwoAbsorbs f x B → I.TwoAbsorbs f x C → (B ∩ C).Nonempty) ∧
    (∀ x y (B : Set D) (l : List (Set (D × D) × V)), IsPat I.rels x l y →
      I.TwoAbsorbs f x B → I.TwoAbsorbs f y (plusPat I y B l)) := by
  have hpot : ∀ z a b, a ∈ I.pot z → b ∈ I.pot z → f z a b ∈ I.pot z := by
    intro z a b ha hb
    rcases (hf.1 z a ha b hb).1 with h | h
    · rw [h]
      exact ha
    · rw [h]
      exact hb
  constructor
  · intro x B C hB hC
    rcases hB.1 with ⟨b, hb⟩
    rcases hC.1 with ⟨c, hc⟩
    refine ⟨f x b c, ?_, ?_⟩
    · exact (hB.2.2 b hb c (hC.2.1 hc)).1
    · exact (hC.2.2 c hc b (hB.2.1 hb)).2
  · intro x y B l hp hB
    obtain ⟨hfwd, hback, hpol⟩ := path_facts I hAC f hf hp
    refine ⟨?_, ?_, ?_⟩
    · rcases hB.1 with ⟨a, ha⟩
      obtain ⟨b, hb, hab⟩ := hfwd a (hB.2.1 ha)
      exact ⟨b, hb, a, ha, hab⟩
    · intro b hb
      exact hb.1
    · intro b hb a ha
      rcases hb with ⟨hbpot, b0, hb0, hbpath⟩
      obtain ⟨a0, ha0, hapath⟩ := hback a ha
      obtain ⟨hleft, hright⟩ := hB.2.2 b0 hb0 a0 ha0
      constructor
      · exact ⟨hpot y b a hbpot ha, f x b0 a0, hleft,
          hpol b0 b a0 a hbpath hapath⟩
      · exact ⟨hpot y a b ha hbpot, f x a0 b0, hright,
          hpol a0 a b0 b hapath hbpath⟩

#print axioms solution
