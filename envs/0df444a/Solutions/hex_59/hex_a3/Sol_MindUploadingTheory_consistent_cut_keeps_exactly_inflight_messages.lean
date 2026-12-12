-- Prove2me | solution 1 for MindUploadingTheory.consistent_cut_keeps_exactly_inflight_messages
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:13:30.418782+00:00
-- url     : https://prove2.me/submissions/fc6f0701-0b9f-48d9-883e-55fd7cff76ab

import Definitions.hex_d2.hex_7c.Def_MUT_ConsistentSnapshots
open MindUploadingTheory

theorem solution
    {E M : Type} [PartialOrder E] [DecidableEq E] [DecidableEq M]
    (action : E → MUTMessageAction M) (events : List E) (K : Finset E)
    (horder : events.Pairwise (fun e f => ¬ f ≤ e))
    (hcut : MUTCutClosed events K)
    (hsend : ∀ e ∈ events, ∀ f ∈ events, ∀ m,
      action e = .send m → action f = .send m → e = f)
    (hrecv : ∀ e ∈ events, ∀ f ∈ events, ∀ m,
      action e = .receive m → action f = .receive m → e = f)
    (hcausal : ∀ e ∈ events, ∀ m, action e = .receive m →
      ∃ f ∈ events, action f = .send m ∧ f < e) :
    let before := mutCutBefore events K
    mutMessageReceives action before ⊆ mutMessageSends action before ∧
    mutPendingMessages action before =
      mutMessageSends action before \ mutMessageReceives action before ∧
    (∀ m, m ∈ mutPendingMessages action before ↔
      (∃ e ∈ events, e ∈ K ∧ action e = .send m) ∧
      ¬ (∃ e ∈ events, e ∈ K ∧ action e = .receive m)) := by
  intro before
  have hS0 : ∀ (l : List E) (m : M), m ∈ mutMessageSends action l ↔ ∃ e ∈ l, action e = .send m := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro m; simp [mutMessageSends]
    | append_singleton l e ih =>
      intro m
      rcases h : action e with _ | m0 | m0
      · have : mutMessageSends action (l ++ [e]) = mutMessageSends action l := by
          unfold mutMessageSends; rw [List.foldl_append]; simp [h]
        rw [this, ih]; simp [h]
      · have : mutMessageSends action (l ++ [e]) = insert m0 (mutMessageSends action l) := by
          unfold mutMessageSends; rw [List.foldl_append]; simp [h]
        rw [this, Finset.mem_insert, ih]; simp [h, or_and_right, exists_or, eq_comm]; exact Or.comm
      · have : mutMessageSends action (l ++ [e]) = mutMessageSends action l := by
          unfold mutMessageSends; rw [List.foldl_append]; simp [h]
        rw [this, ih]; simp [h]
  have hR0 : ∀ (l : List E) (m : M), m ∈ mutMessageReceives action l ↔ ∃ e ∈ l, action e = .receive m := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro m; simp [mutMessageReceives]
    | append_singleton l e ih =>
      intro m
      rcases h : action e with _ | m0 | m0
      · have : mutMessageReceives action (l ++ [e]) = mutMessageReceives action l := by
          unfold mutMessageReceives; rw [List.foldl_append]; simp [h]
        rw [this, ih]; simp [h]
      · have : mutMessageReceives action (l ++ [e]) = mutMessageReceives action l := by
          unfold mutMessageReceives; rw [List.foldl_append]; simp [h]
        rw [this, ih]; simp [h]
      · have : mutMessageReceives action (l ++ [e]) = insert m0 (mutMessageReceives action l) := by
          unfold mutMessageReceives; rw [List.foldl_append]; simp [h]
        rw [this, Finset.mem_insert, ih]; simp [h, or_and_right, exists_or, eq_comm]; exact Or.comm
  have hS := hS0 before
  have hR := hR0 before
  have memB : ∀ e, e ∈ before ↔ e ∈ events ∧ e ∈ K := by
    intro e; simp [before, mutCutBefore]
  have pwB : before.Pairwise (fun e f => ¬ f ≤ e) := horder.sublist List.filter_sublist
  have pend : ∀ l : List E, (∃ rest, l ++ rest = before) → ∀ m,
      (m ∈ mutPendingMessages action l ↔
        (∃ e ∈ l, action e = .send m) ∧ ¬ ∃ e ∈ l, action e = .receive m) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _ m; simp [mutPendingMessages]
    | append_singleton l e ih =>
      intro ⟨rest, hrest⟩ m
      have ih' := ih ⟨e :: rest, by simpa using hrest⟩
      have heB : e ∈ before := by rw [← hrest]; simp
      have hpw : (l ++ e :: rest).Pairwise (fun e f => ¬ f ≤ e) := by
        have hh : l ++ e :: rest = before := by rw [← hrest]; simp
        rw [hh]; exact pwB
      have hlt : ∀ r ∈ l, ¬ e ≤ r := by
        intro r hr
        rw [List.pairwise_append] at hpw
        exact hpw.2.2 r hr e (by simp)
      have hpm : mutPendingMessages action (l ++ [e]) = mutPendingStep (mutPendingMessages action l) (action e) := by
        simp [mutPendingMessages, List.foldl_append]
      rw [hpm]
      rcases h : action e with _ | m0 | m0
      · simp only [mutPendingStep]; rw [ih' m]; simp [h]
      · simp only [mutPendingStep, Finset.mem_insert]
        by_cases hm : m = m0
        · subst hm
          simp only [true_or, true_iff]
          refine ⟨⟨e, by simp, h⟩, ?_⟩
          rintro ⟨r, hr, hra⟩
          simp only [List.mem_append, List.mem_singleton] at hr
          rcases hr with hr | hr
          · have hrB : r ∈ before := by rw [← hrest]; simp [hr]
            obtain ⟨f, hf, hfs, hflt⟩ := hcausal r ((memB r).1 hrB).1 m hra
            have := hsend f hf e ((memB e).1 heB).1 m hfs h
            subst this
            exact hlt r hr hflt.le
          · subst hr; rw [h] at hra; cases hra
        · have hm' : m0 ≠ m := Ne.symm hm
          rw [ih' m]; simp [h, hm, hm']
      · simp only [mutPendingStep, Finset.mem_erase]
        by_cases hm : m = m0
        · subst hm; simp [h]
        · have hm' : m0 ≠ m := Ne.symm hm
          rw [ih' m]; simp [h, hm, hm']
  have pendB := pend before ⟨[], by simp⟩
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    rw [hR] at hm
    obtain ⟨e, he, hre⟩ := hm
    obtain ⟨heE, heK⟩ := (memB e).1 he
    obtain ⟨f, hf, hfs, hflt⟩ := hcausal e heE m hre
    exact (hS m).2 ⟨f, (memB f).2 ⟨hf, hcut e heE f hf hflt.le heK⟩, hfs⟩
  · ext m
    rw [pendB, Finset.mem_sdiff, hS, hR]
  · intro m
    rw [pendB]
    simp only [memB]
    constructor
    · rintro ⟨⟨e, ⟨h1, h2⟩, h3⟩, hn⟩
      exact ⟨⟨e, h1, h2, h3⟩, fun ⟨e, h1, h2, h3⟩ => hn ⟨e, ⟨h1, h2⟩, h3⟩⟩
    · rintro ⟨⟨e, h1, h2, h3⟩, hn⟩
      exact ⟨⟨e, ⟨h1, h2⟩, h3⟩, fun ⟨e, ⟨h1, h2⟩, h3⟩ => hn ⟨e, h1, h2, h3⟩⟩


