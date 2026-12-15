-- Prove2me | solution 1 for GrossmanInevitable.Intersection.lemma_1_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:11:59.596956+00:00
-- url     : https://prove2.me/submissions/6c969439-ed54-4483-9c3e-2b8929242333

import Mathlib
import Definitions.hex_54.hex_35.Def_GrossmanInevitable_Intersection_Relation
import Definitions.hex_ad.hex_2c.Def_GrossmanInevitable_Intersection_Inevitable

open GrossmanInevitable.Intersection OneOfManyCC

namespace L14Aux

theorem eval_of_transcript {A B O : Type} (π : Protocol A B O) :
    ∀ (a a' : A) (b b' : B), transcript π a b = transcript π a' b' →
      π.eval a b = π.eval a' b' := by
  induction π with
  | leaf o => intro a a' b b' _; rfl
  | alice f p₀ p₁ ih₀ ih₁ =>
    intro a a' b b' h
    simp only [transcript, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Protocol.eval]
    by_cases hf : f a = true
    · have hf' : f a' = true := by rw [← h1]; exact hf
      rw [if_pos hf, if_pos hf']; rw [if_pos hf, if_pos hf'] at h2; exact ih₁ _ _ _ _ h2
    · have hf' : ¬ f a' = true := by rw [← h1]; exact hf
      rw [if_neg hf, if_neg hf']; rw [if_neg hf, if_neg hf'] at h2; exact ih₀ _ _ _ _ h2
  | bob g p₀ p₁ ih₀ ih₁ =>
    intro a a' b b' h
    simp only [transcript, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Protocol.eval]
    by_cases hf : g b = true
    · have hf' : g b' = true := by rw [← h1]; exact hf
      rw [if_pos hf, if_pos hf']; rw [if_pos hf, if_pos hf'] at h2; exact ih₁ _ _ _ _ h2
    · have hf' : ¬ g b' = true := by rw [← h1]; exact hf
      rw [if_neg hf, if_neg hf']; rw [if_neg hf, if_neg hf'] at h2; exact ih₀ _ _ _ _ h2

theorem cut_paste {A B O : Type} (π : Protocol A B O) :
    ∀ (a a' : A) (b b' : B), transcript π a b = transcript π a' b' →
      transcript π a b' = transcript π a b := by
  induction π with
  | leaf o => intro a a' b b' _; rfl
  | alice f p₀ p₁ ih₀ ih₁ =>
    intro a a' b b' h
    simp only [transcript, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [transcript]
    by_cases hf : f a = true
    · have hf' : f a' = true := by rw [← h1]; exact hf
      simp only [if_pos hf]; rw [if_pos hf, if_pos hf'] at h2; rw [ih₁ _ _ _ _ h2]
    · have hf' : ¬ f a' = true := by rw [← h1]; exact hf
      simp only [if_neg hf]; rw [if_neg hf, if_neg hf'] at h2; rw [ih₀ _ _ _ _ h2]
  | bob g p₀ p₁ ih₀ ih₁ =>
    intro a a' b b' h
    simp only [transcript, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [transcript]
    by_cases hf : g b = true
    · have hf' : g b' = true := by rw [← h1]; exact hf
      rw [if_pos hf]; rw [if_pos hf, if_pos hf'] at h2; rw [ih₁ _ _ _ _ h2]
      simp [hf', hf]
    · have hf' : ¬ g b' = true := by rw [← h1]; exact hf
      rw [if_neg hf]; rw [if_neg hf, if_neg hf'] at h2; rw [ih₀ _ _ _ _ h2]
      simp [hf', hf]

theorem rect_of_transcript {A B O : Type} (π : Protocol A B O) (σ : List Bool) :
    ∃ X : Set A, ∃ Y : Set B, {p : A × B | transcript π p.1 p.2 = σ} = X ×ˢ Y := by
  refine ⟨{a | ∃ b, transcript π a b = σ}, {b | ∃ a, transcript π a b = σ}, ?_⟩
  ext ⟨a, b⟩
  simp only [Set.mem_setOf_eq, Set.mem_prod]
  constructor
  · intro h; exact ⟨⟨b, h⟩, ⟨a, h⟩⟩
  · rintro ⟨⟨b1, h1⟩, ⟨a1, h2⟩⟩
    have := cut_paste π a a1 b1 b (h1.trans h2.symm)
    rw [this]; exact h1

def revealA {A B O : Type} [DecidableEq A] : List A → (A → Protocol A B O) → Protocol A B O → Protocol A B O
  | [], _, d => d
  | x :: l, k, d => .alice (fun a => decide (a = x)) (revealA l k d) (k x)

def revealB {A B O : Type} [DecidableEq B] : List B → (B → Protocol A B O) → Protocol A B O → Protocol A B O
  | [], _, d => d
  | x :: l, k, d => .bob (fun b => decide (b = x)) (revealB l k d) (k x)

theorem revealA_eval {A B O : Type} [DecidableEq A] (l : List A) (k : A → Protocol A B O)
    (d : Protocol A B O) (a : A) (b : B) (h : a ∈ l) :
    (revealA l k d).eval a b = (k a).eval a b := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [revealA, Protocol.eval]
    by_cases hx : a = x
    · subst hx; simp
    · have : ¬ (decide (a = x) = true) := by simpa using hx
      rw [if_neg this]
      exact ih (by simpa [hx] using h)

theorem revealB_eval {A B O : Type} [DecidableEq B] (l : List B) (k : B → Protocol A B O)
    (d : Protocol A B O) (a : A) (b : B) (h : b ∈ l) :
    (revealB l k d).eval a b = (k b).eval a b := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [revealB, Protocol.eval]
    by_cases hx : b = x
    · subst hx; simp
    · have : ¬ (decide (b = x) = true) := by simpa using hx
      rw [if_neg this]
      exact ih (by simpa [hx] using h)

theorem exists_reveal {A B O : Type} [Finite A] [Finite B] (g : A → B → O) (d : O) :
    ∃ π : Protocol A B O, ∀ a b, π.eval a b = g a b := by
  classical
  haveI := Fintype.ofFinite A
  haveI := Fintype.ofFinite B
  refine ⟨revealA (Finset.univ : Finset A).toList
    (fun a' => revealB (Finset.univ : Finset B).toList (fun b' => Protocol.leaf (g a' b')) (.leaf d))
    (.leaf d), fun a b => ?_⟩
  rw [revealA_eval _ _ _ a b (by simp)]
  rw [revealB_eval _ _ _ a b (by simp)]
  rfl

theorem cost_le_depth {A B O : Type} (π : Protocol A B O) (a : A) (b : B) :
    cost π a b ≤ π.depth := by
  induction π with
  | leaf o => simp [cost, transcript]
  | alice f p₀ p₁ ih₀ ih₁ =>
    simp only [cost, transcript, Protocol.depth, List.length_cons] at *
    split_ifs
    · have := ih₁; have := le_max_right p₀.depth p₁.depth; omega
    · have := ih₀; have := le_max_left p₀.depth p₁.depth; omega
  | bob g p₀ p₁ ih₀ ih₁ =>
    simp only [cost, transcript, Protocol.depth, List.length_cons] at *
    split_ifs
    · have := ih₁; have := le_max_right p₀.depth p₁.depth; omega
    · have := ih₀; have := le_max_left p₀.depth p₁.depth; omega

end L14Aux

open L14Aux

theorem exists_opt {A B W : Type} [Finite A] [Finite B] (R : A → B → W → Prop) (P : Set (A × B)) :
    ∃ π : Protocol A B (Option W), ∀ p ∈ P,
      CorrectOut R p.1 p.2 (π.eval p.1 p.2) ∧ cost π p.1 p.2 ≤ DPromise R P := by
  classical
  have hne : {c : ℕ | ∃ π : Protocol A B (Option W),
      ∀ p ∈ P, CorrectOut R p.1 p.2 (π.eval p.1 p.2) ∧ cost π p.1 p.2 ≤ c}.Nonempty := by
    obtain ⟨π, hπ⟩ := exists_reveal (A := A) (B := B)
      (fun a b => if h : ∃ w, R a b w then some h.choose else none) none
    refine ⟨Protocol.depth π, π, fun p _ => ⟨?_, ?_⟩⟩
    · rw [hπ]
      by_cases h : ∃ w, R p.1 p.2 w
      · simp only [h, dif_pos, CorrectOut]; exact h.choose_spec
      · simp only [h, dif_neg, not_false_eq_true, CorrectOut]
    · exact cost_le_depth _ _ _
  exact Nat.sInf_mem hne


theorem solution {A B W : Type} [Fintype A] [Fintype B] (R : A → B → W → Prop)
    (f : A → B → Bool) (hf : ∀ a b, f a b = true → ∃ w, R a b w) :
    IsLeast {α : ℕ | IsInevitableBool f R (α : ENNReal)} (oneRectMax f R) := by
  classical
  constructor
  · intro πf hπf
    refine ⟨fun σ => (exists_opt R {p : A × B | transcript πf p.1 p.2 = σ}).choose, ?_⟩
    intro a b hα
    have hfab : f a b = true := by
      by_contra h
      simp [h] at hα
    simp only [hfab, if_true]
    have hs := (exists_opt R {p : A × B | transcript πf p.1 p.2 = transcript πf a b}).choose_spec
      (a, b) rfl
    refine ⟨hs.1, ?_⟩
    have hle : DPromise R {p : A × B | transcript πf p.1 p.2 = transcript πf a b} ≤ oneRectMax f R := by
      obtain ⟨X, Y, hXY⟩ := rect_of_transcript πf (transcript πf a b)
      rw [hXY]
      have hbdd : BddAbove {d : ℕ | ∃ X : Set A, ∃ Y : Set B, (X ×ˢ Y).Nonempty ∧
          X ×ˢ Y ⊆ {p | f p.1 p.2 = true} ∧ d = DPromise R (X ×ˢ Y)} := by
        apply Set.Finite.bddAbove
        apply (Set.finite_range (fun q : Set A × Set B => DPromise R (q.1 ×ˢ q.2))).subset
        rintro d ⟨X, Y, _, _, rfl⟩
        exact ⟨(X, Y), rfl⟩
      apply le_csSup hbdd
      refine ⟨X, Y, ?_, ?_, rfl⟩
      · refine ⟨(a, b), ?_⟩
        rw [← hXY]; rfl
      · intro p hp
        rw [← hXY] at hp
        have h1 := eval_of_transcript πf p.1 a p.2 b hp
        show f p.1 p.2 = true
        rw [← hπf, h1, hπf, hfab]
    exact_mod_cast hs.2.trans hle
  · intro m hm
    apply csSup_le'
    rintro d ⟨X, Y, hne, hsub, rfl⟩
    obtain ⟨π0, h0⟩ := exists_reveal f false
    let πf : Protocol A B Bool :=
      .alice (fun a => decide (a ∈ X)) π0
        (.bob (fun b => decide (b ∈ Y)) π0 (.leaf true))
    have hev : ∀ a b, πf.eval a b = f a b := by
      intro a b
      by_cases ha : a ∈ X
      · by_cases hb : b ∈ Y
        · have : f a b = true := hsub (show (a, b) ∈ X ×ˢ Y from ⟨ha, hb⟩)
          simp [πf, Protocol.eval, ha, hb, this]
        · simp [πf, Protocol.eval, ha, hb, h0]
      · simp [πf, Protocol.eval, ha, h0]
    obtain ⟨πR, hπR⟩ := hm πf hev
    obtain ⟨⟨a0, b0⟩, ha0, hb0⟩ := hne
    have htr : ∀ a ∈ X, ∀ b ∈ Y, transcript πf a b = [true, true] := by
      intro a ha b hb
      simp [πf, transcript, ha, hb]
    apply Nat.sInf_le
    refine ⟨πR [true, true], fun p hp => ?_⟩
    have hfp : f p.1 p.2 = true := hsub hp
    have := hπR p.1 p.2 (by simp [hfp])
    rw [htr p.1 hp.1 p.2 hp.2] at this
    simp only [hfp, if_true] at this
    refine ⟨this.1, ?_⟩
    exact_mod_cast this.2
