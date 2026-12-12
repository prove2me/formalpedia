-- Prove2me | solution 1 for MindUploadingTheory.consistent_cut_realizes_reachable_snapshot
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:09:32.820859+00:00
-- url     : https://prove2.me/submissions/46a0e972-a1c7-4aec-99f2-d554aac0df26

import Definitions.hex_d2.hex_7c.Def_MUT_ConsistentSnapshots
open MindUploadingTheory

theorem solution
    {E S P L : Type} [PartialOrder E] [DecidableEq E] [DecidableEq P]
    (enabled : S → E → Prop) (step : E → S → S)
    (owner : E → P) (localState : P → S → L) (localStep : E → L → L)
    (hloc : ∀ p e s, localState p (step e s) =
      if owner e = p then localStep e (localState p s) else localState p s)
    (hexchange : MUTIndependentExchange enabled step)
    (s : S) (events : List E) (K : Finset E)
    (hexec : mutSnapshotExecutable enabled step s events)
    (horder : events.Pairwise (fun e f => ¬ f ≤ e))
    (hchain : ∀ e ∈ events, ∀ f ∈ events, owner e = owner f → e ≤ f ∨ f ≤ e)
    (hcut : MUTCutClosed events K) :
    let before := mutCutBefore events K
    let after := mutCutAfter events K
    mutSnapshotExecutable enabled step s (before ++ after) ∧
    mutSnapshotExecutable enabled step s before ∧
    mutSnapshotExecutable enabled step (mutSnapshotRun step s before) after ∧
    mutSnapshotRun step (mutSnapshotRun step s before) after =
      mutSnapshotRun step s events ∧
    (∀ p, ∃ rest, mutProcessEvents owner p events =
      mutProcessEvents owner p before ++ rest) ∧
    (∀ p, localState p (mutSnapshotRun step s before) =
      mutSnapshotRun localStep (localState p s) (mutProcessEvents owner p before)) := by
  intro before after
  have runc : ∀ (s : S) (e : E) (l : List E), mutSnapshotRun step s (e :: l) = mutSnapshotRun step (step e s) l := by
    intro s e l; rfl
  have runa : ∀ (s : S) (l1 l2 : List E), mutSnapshotRun step s (l1 ++ l2) = mutSnapshotRun step (mutSnapshotRun step s l1) l2 := by
    intro s l1 l2; simp [mutSnapshotRun, List.foldl_append]
  have execa : ∀ (l1 l2 : List E) (s : S), mutSnapshotExecutable enabled step s (l1 ++ l2) ↔
      mutSnapshotExecutable enabled step s l1 ∧ mutSnapshotExecutable enabled step (mutSnapshotRun step s l1) l2 := by
    intro l1
    induction l1 with
    | nil => intro l2 s; simp [mutSnapshotExecutable, mutSnapshotRun]
    | cons e l ih =>
      intro l2 s
      simp only [List.cons_append, mutSnapshotExecutable, ih, runc, and_assoc]
  have move : ∀ (e : E) (B A : List E) (s : S), (∀ b ∈ B, ¬ e ≤ b ∧ ¬ b ≤ e) →
      mutSnapshotExecutable enabled step s (e :: (B ++ A)) →
      mutSnapshotExecutable enabled step s (B ++ e :: A) ∧
      mutSnapshotRun step s (B ++ e :: A) = mutSnapshotRun step s (e :: (B ++ A)) := by
    intro e B
    induction B with
    | nil => intro A s _ h; exact ⟨h, rfl⟩
    | cons b B ih =>
      intro A s hinc h
      obtain ⟨h1, h2⟩ := hinc b (by simp)
      simp only [List.cons_append, mutSnapshotExecutable] at h
      obtain ⟨he, hb, hrest⟩ := h
      obtain ⟨hx, hcomm⟩ := hexchange e b s h1 h2 ⟨he, hb, trivial⟩
      simp only [mutSnapshotExecutable] at hx
      obtain ⟨hb', he', -⟩ := hx
      have hrest' : mutSnapshotExecutable enabled step (step e (step b s)) (B ++ A) := by
        rw [← hcomm]; exact hrest
      obtain ⟨i1, i2⟩ := ih A (step b s) (fun x hx => hinc x (by simp [hx])) ⟨he', hrest'⟩
      refine ⟨by simp only [List.cons_append, mutSnapshotExecutable]; exact ⟨hb', i1⟩, ?_⟩
      simp only [List.cons_append, runc] at i2 ⊢
      rw [i2, hcomm]
  have cut : ∀ (l : List E) (s : S), l.Pairwise (fun e f => ¬ f ≤ e) → MUTCutClosed l K →
      mutSnapshotExecutable enabled step s l →
      mutSnapshotExecutable enabled step s (mutCutBefore l K ++ mutCutAfter l K) ∧
      mutSnapshotRun step s (mutCutBefore l K ++ mutCutAfter l K) = mutSnapshotRun step s l := by
    intro l
    induction l with
    | nil => intro s _ _ h; exact ⟨h, rfl⟩
    | cons e es ih =>
      intro s hp hc h
      rw [List.pairwise_cons] at hp
      have hc' : MUTCutClosed es K := fun x hx y hy => hc x (by simp [hx]) y (by simp [hy])
      simp only [mutSnapshotExecutable] at h
      obtain ⟨i1, i2⟩ := ih (step e s) hp.2 hc' h.2
      by_cases hk : e ∈ K
      · simp only [mutCutBefore, mutCutAfter, List.filter_cons, hk, decide_true, if_true,
          not_true_eq_false, decide_false, if_false, List.cons_append, mutSnapshotExecutable, runc] at i1 i2 ⊢
        exact ⟨⟨h.1, i1⟩, i2⟩
      · have hm := move e (mutCutBefore es K) (mutCutAfter es K) s ?_ ⟨h.1, i1⟩
        · simp only [mutCutBefore, mutCutAfter, List.filter_cons, hk, decide_false, if_false,
            not_false_eq_true, decide_true, if_true, Bool.false_eq_true] at hm i1 i2 ⊢
          refine ⟨hm.1, ?_⟩
          rw [hm.2, runc, i2, runc]
        · intro b hb
          simp only [mutCutBefore, List.mem_filter, decide_eq_true_eq] at hb
          refine ⟨fun heb => hk (hc b (by simp [hb.1]) e (by simp) heb hb.2), hp.1 b hb.1⟩
  obtain ⟨c1, c2⟩ := cut events s horder hcut hexec
  have ea := (execa before after s).1 c1
  have proc : ∀ (p : P) (l : List E), l.Pairwise (fun e f => ¬ f ≤ e) → MUTCutClosed l K →
      (∀ e ∈ l, ∀ f ∈ l, owner e = owner f → e ≤ f ∨ f ≤ e) →
      mutProcessEvents owner p l = mutProcessEvents owner p (mutCutBefore l K) ++ mutProcessEvents owner p (mutCutAfter l K) := by
    intro p l
    induction l with
    | nil => intros; rfl
    | cons e es ih =>
      intro hp hc hch
      rw [List.pairwise_cons] at hp
      have hc' : MUTCutClosed es K := fun x hx y hy => hc x (by simp [hx]) y (by simp [hy])
      have hch' : ∀ e ∈ es, ∀ f ∈ es, owner e = owner f → e ≤ f ∨ f ≤ e :=
        fun x hx y hy => hch x (by simp [hx]) y (by simp [hy])
      have i := ih hp.2 hc' hch'
      by_cases hk : e ∈ K
      · simp only [mutProcessEvents, mutCutBefore, mutCutAfter, List.filter_cons, hk, decide_true, if_true,
          not_true_eq_false, decide_false, if_false, Bool.false_eq_true] at i ⊢
        split_ifs <;> simp [i]
      · simp only [mutProcessEvents, mutCutBefore, mutCutAfter, List.filter_cons, hk, decide_false, if_false,
          not_false_eq_true, decide_true, if_true, Bool.false_eq_true] at i ⊢
        by_cases ho : owner e = p
        · have hnil : List.filter (fun x => decide (owner x = p)) (List.filter (fun x => decide (x ∈ K)) es) = [] := by
            rw [List.filter_eq_nil_iff]
            intro b hb
            simp only [List.mem_filter, decide_eq_true_eq] at hb
            simp only [decide_eq_true_eq]
            intro hob
            rcases hch e (by simp) b (by simp [hb.1]) (by rw [ho, hob]) with h1 | h1
            · exact hk (hc b (by simp [hb.1]) e (by simp) h1 hb.2)
            · exact hp.1 b hb.1 h1
          simp only [ho, decide_true, if_true, i, hnil, List.nil_append]
        · simp only [ho, decide_false, if_false, i, Bool.false_eq_true]
  have loc : ∀ (p : P) (l : List E) (s : S), localState p (mutSnapshotRun step s l) =
      mutSnapshotRun localStep (localState p s) (mutProcessEvents owner p l) := by
    intro p l
    induction l with
    | nil => intro s; rfl
    | cons e es ih =>
      intro s
      rw [runc, ih, hloc]
      by_cases ho : owner e = p
      · simp [mutProcessEvents, List.filter_cons, ho, mutSnapshotRun]
      · simp [mutProcessEvents, List.filter_cons, ho]
  refine ⟨c1, ea.1, ea.2, ?_, ?_, ?_⟩
  · rw [← runa]; exact c2
  · intro p
    exact ⟨_, proc p events horder hcut hchain⟩
  · intro p; exact loc p before s


