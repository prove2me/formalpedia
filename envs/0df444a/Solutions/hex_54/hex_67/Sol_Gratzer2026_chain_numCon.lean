-- Prove2me | solution 1 for Gratzer2026.chain_numCon
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T10:17:33.460885+00:00
-- url     : https://prove2.me/submissions/73307b49-a590-40bb-b962-c639c89506ea

import Definitions.hex_70.hex_ec.Def_Gratzer2026_Defs
import Mathlib

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

open Gratzer2026 in
theorem solution {α : Type*} [LinearOrder α] [Fintype α] : numCon α = 2 ^ (Nat.card α - 1) := by
  classical
  -- a congruence of a chain is determined by the set of "cuts" `a | succ a` it separates
  let f : Set {a : α // ¬ IsMax a} → LatticeCon α := fun S =>
    { r := fun x y => ∀ a ∈ S, (x ≤ a.1 ↔ y ≤ a.1)
      iseqv := ⟨fun _ _ _ => Iff.rfl, fun h a ha => (h a ha).symm,
        fun h h' a ha => (h a ha).trans (h' a ha)⟩
      inf := fun h h' a ha => by rw [inf_le_iff, inf_le_iff, h a ha, h' a ha]
      sup := fun h h' a ha => by rw [sup_le_iff, sup_le_iff, h a ha, h' a ha] }
  have hcov : ∀ a : {a : α // ¬ IsMax a}, ∃ b, a.1 ⋖ b := fun a => by
    obtain ⟨b, hb⟩ := not_isMax_iff.1 a.2
    obtain ⟨c, hc, -⟩ := hb.exists_covby_le
    exact ⟨c, hc⟩
  have hsub : ∀ S T, f S = f T → S ⊆ T := by
    intro S T h a ha
    obtain ⟨b, hb⟩ := hcov a
    have h1 : ¬ (f S).r a.1 b := fun h' => by simpa [hb.lt.not_ge] using h' a ha
    rw [h] at h1
    change ¬ ∀ c ∈ T, (a.1 ≤ c.1 ↔ b ≤ c.1) at h1
    obtain ⟨c, h1⟩ := not_forall.1 h1
    obtain ⟨hc, h2⟩ := Classical.not_imp.1 h1
    have hh : a.1 ≤ c.1 ∧ ¬ b ≤ c.1 := by
      by_cases h3 : b ≤ c.1
      · exact absurd ⟨fun _ => h3, fun _ => hb.lt.le.trans h3⟩ h2
      · exact ⟨by_contra fun h4 => h2 ⟨fun h5 => absurd h5 h4, fun h5 => absurd h5 h3⟩, h3⟩
    have : c = a := Subtype.ext (le_antisymm (not_lt.1 fun h4 => hb.2 h4 (not_le.1 hh.2)) hh.1)
    exact this ▸ hc
  have ext : ∀ a b : LatticeCon α, (∀ x y, a.r x y ↔ b.r x y) → a = b := by
    intro a b h
    cases a; cases b
    congr
    exact Setoid.ext h
  have hs : ∀ θ : LatticeCon α, f {a | ∃ b, a.1 ⋖ b ∧ ¬ θ.r a.1 b} = θ := by
    intro θ
    have cvx : ∀ {p q r : α}, p ≤ q → q ≤ r → θ.r p r → θ.r p q ∧ θ.r q r := by
      intro p q r h1 h2 h
      have a := θ.inf h (θ.refl q)
      have b := θ.sup h (θ.refl q)
      rw [inf_eq_left.2 h1, inf_eq_right.2 h2] at a
      rw [sup_eq_right.2 h1, sup_eq_left.2 h2] at b
      exact ⟨a, b⟩
    have chain : ∀ x y, x < y → ¬ θ.r x y → ∃ a b, x ≤ a ∧ a ⋖ b ∧ b ≤ y ∧ ¬ θ.r a b := by
      intro x
      induction x using WellFoundedGT.induction with
      | _ x ih =>
        intro y hxy hn
        obtain ⟨x', hx', hle⟩ := hxy.exists_covby_le
        by_cases h : θ.r x x'
        · have hlt : x' < y := lt_of_le_of_ne hle (by rintro rfl; exact hn h)
          obtain ⟨a, b, h1, h2, h3, h4⟩ := ih x' hx'.lt y hlt (fun h' => hn (θ.trans h h'))
          exact ⟨a, b, hx'.lt.le.trans h1, h2, h3, h4⟩
        · exact ⟨x, x', le_rfl, hx', hle, h⟩
    refine ext _ _ fun x y => ?_
    have L : ∀ x y, x ≤ y → ((f {a | ∃ b, a.1 ⋖ b ∧ ¬ θ.r a.1 b}).r x y ↔ θ.r x y) := by
      intro x y hxy
      constructor
      · intro h
        by_contra hn
        have hne : x ≠ y := by rintro rfl; exact hn (θ.refl _)
        obtain ⟨a, b, h1, h2, h3, h4⟩ := chain x y (lt_of_le_of_ne hxy hne) hn
        have := (h ⟨a, not_isMax_iff.2 ⟨b, h2.lt⟩⟩ ⟨b, h2, h4⟩).1 h1
        exact absurd (h2.lt.trans_le h3) (not_lt.2 this)
      · intro h a ⟨b, hb, hn⟩
        refine ⟨fun h1 => ?_, fun h1 => hxy.trans h1⟩
        by_contra h2
        exact hn (cvx hb.lt.le (hb.ge_of_gt (not_le.1 h2)) (cvx h1 (not_le.1 h2).le h).2).1
    rcases le_total x y with h | h
    · exact L x y h
    · exact ⟨fun h' => θ.symm ((L y x h).1 ((f {a | ∃ b, a.1 ⋖ b ∧ ¬ θ.r a.1 b}).symm h')),
        fun h' => (f {a | ∃ b, a.1 ⋖ b ∧ ¬ θ.r a.1 b}).symm ((L y x h).2 (θ.symm h'))⟩
  have hbij : Function.Bijective f :=
    ⟨fun S T h => (hsub S T h).antisymm (hsub T S h.symm), fun θ => ⟨_, hs θ⟩⟩
  rw [numCon, ← Nat.card_congr (Equiv.ofBijective f hbij)]
  rw [Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card]
  congr 1
  rcases isEmpty_or_nonempty α with h | ⟨⟨x⟩⟩
  · simp
  · have hm : ∀ a : α, ¬ IsMax a ↔ a ≠ Finset.univ.max' ⟨x, Finset.mem_univ x⟩ := by
      intro a
      refine ⟨fun h h' => h ?_, fun h => ?_⟩
      · subst h'
        exact fun b _ => Finset.le_max' _ _ (Finset.mem_univ b)
      · exact not_isMax_iff.2 ⟨_, lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_univ a)) h⟩
    simp only [hm]
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
