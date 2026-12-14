-- Prove2me | solution 1 for MindUpload.AnchorThreshold.exactAnchoredThresholdCalendar
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T20:58:50.957356+00:00
-- url     : https://prove2.me/submissions/c81cdb3a-2e0a-4c87-8a1a-39a383945bce

import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega


theorem solution
    (S : List ℕ) (lo hi up down : ℕ → ℤ) (a : ℕ) (t : ℤ) :
    let g : ℕ → ℕ → ℤ := fun i j => max (up j - up i) (down i - down j)
    (∃ f : ℕ → ℤ, f a = t ∧
      (∀ i ∈ S, lo i ≤ f i ∧ f i ≤ hi i) ∧
      (∀ i j, f j - f i ≤ g i j)) ↔
      (∀ i ∈ S, ∀ j ∈ S, lo j ≤ hi i + g i j) ∧
      (∀ i ∈ S, lo i - g a i ≤ t ∧ t ≤ hi i + g i a) := by
  intro g
  have tri : ∀ i j k, g i k ≤ g i j + g j k := by
    intro i j k; simp only [g]; omega
  have g0 : ∀ i, g i i = 0 := by intro i; simp only [g]; omega
  have key : ∀ (L : List ℕ) (v : ℕ → ℤ) (c : ℤ),
      (c ≤ L.foldr (fun i acc => max (v i) acc) c) ∧
      (∀ i ∈ L, v i ≤ L.foldr (fun i acc => max (v i) acc) c) ∧
      (∀ B, c ≤ B → (∀ i ∈ L, v i ≤ B) → L.foldr (fun i acc => max (v i) acc) c ≤ B) := by
    intro L v c
    induction L with
    | nil => simp
    | cons x L ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.foldr_cons]; omega
      · intro i hiL
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hiL with rfl | hiL
        · omega
        · have := h2 i hiL; omega
      · intro B hc hB
        simp only [List.foldr_cons]
        have := hB x List.mem_cons_self
        have := h3 B hc (fun i hiL => hB i (List.mem_cons_of_mem _ hiL))
        omega
  constructor
  · rintro ⟨f, hfa, hS, hg⟩
    refine ⟨fun i hiS j hjS => ?_, fun i hiS => ⟨?_, ?_⟩⟩
    · have := hg i j; have := (hS j hjS).1; have := (hS i hiS).2; omega
    · have := hg a i; have := (hS i hiS).1; omega
    · have := hg i a; have := (hS i hiS).2; omega
  · rintro ⟨h1, h2⟩
    let F : ℕ → ℤ := fun x => S.foldr (fun i acc => max (lo i - g x i) acc) (t - g x a)
    have Fc : ∀ x, t - g x a ≤ F x := fun x => (key S (fun i => lo i - g x i) (t - g x a)).1
    have Fv : ∀ x, ∀ i ∈ S, lo i - g x i ≤ F x := fun x => (key S (fun i => lo i - g x i) (t - g x a)).2.1
    have Fub : ∀ x B, t - g x a ≤ B → (∀ i ∈ S, lo i - g x i ≤ B) → F x ≤ B :=
      fun x => (key S (fun i => lo i - g x i) (t - g x a)).2.2
    refine ⟨F, ?_, fun i hiS => ⟨?_, ?_⟩, fun i j => ?_⟩
    · have u : F a ≤ t := by
        apply Fub a t
        · have := g0 a; omega
        · intro i hiS; have := (h2 i hiS).1; omega
      have := Fc a; have := g0 a; omega
    · have := Fv i i hiS; have := g0 i; omega
    · apply Fub i (hi i)
      · have := (h2 i hiS).2; omega
      · intro j hjS; have := h1 i hiS j hjS; omega
    · have hb : F j ≤ F i + g i j := by
        apply Fub j
        · have := Fc i; have := tri i j a; omega
        · intro k hk; have := Fv i k hk; have := tri i j k; omega
      omega

