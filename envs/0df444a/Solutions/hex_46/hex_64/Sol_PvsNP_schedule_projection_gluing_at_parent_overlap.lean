-- Prove2me | solution 1 for PvsNP.schedule_projection_gluing_at_parent_overlap
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T17:42:02.829574+00:00
-- url     : https://prove2.me/submissions/60f35729-6ce7-46a6-9378-343602c8058a

import Mathlib

set_option autoImplicit false

namespace PvsNP.ScheduleProjectionGluing

/-- Two chronological words can be glued exactly when they agree on overlap.
Each input word is supported on its own alphabet. -/
theorem glue {A : Type*} (keepLeft keepRight : A → Bool)
    (left right : List A)
    (leftSupported : ∀ a ∈ left, keepLeft a = true)
    (rightSupported : ∀ a ∈ right, keepRight a = true)
    (overlap : left.filter keepRight = right.filter keepLeft) :
    ∃ word : List A, word.filter keepLeft = left ∧ word.filter keepRight = right ∧
      ∀ a ∈ word, keepLeft a = true ∨ keepRight a = true := by
  match left, right with
  | [], right =>
      exact ⟨right, overlap.symm, List.filter_eq_self.mpr rightSupported,
        fun a ha => Or.inr (rightSupported a ha)⟩
  | a :: left, [] =>
      exact ⟨a :: left, List.filter_eq_self.mpr leftSupported, overlap,
        fun b hb => Or.inl (leftSupported b hb)⟩
  | a :: left, b :: right =>
      have al : keepLeft a = true := leftSupported a (by simp)
      have br : keepRight b = true := rightSupported b (by simp)
      have ls : ∀ c ∈ left, keepLeft c = true :=
        fun c hc => leftSupported c (List.mem_cons_of_mem _ hc)
      have rs : ∀ c ∈ right, keepRight c = true :=
        fun c hc => rightSupported c (List.mem_cons_of_mem _ hc)
      cases ar : keepRight a with
      | false =>
          have tails : left.filter keepRight = (b :: right).filter keepLeft := by
            simpa only [List.filter_cons, ar, Bool.false_eq_true, if_false] using overlap
          obtain ⟨w, wl, wr, support⟩ := glue keepLeft keepRight left (b :: right) ls rightSupported tails
          refine ⟨a :: w, ?_, ?_, ?_⟩
          · simp [al, wl]
          · simp [ar, wr]
          · intro c hc
            rcases List.mem_cons.mp hc with eq | rest
            · subst c
              exact Or.inl al
            · exact support c rest
      | true =>
          cases bl : keepLeft b with
          | false =>
              have tails : (a :: left).filter keepRight = right.filter keepLeft := by
                simpa only [List.filter_cons, bl, Bool.false_eq_true, if_false] using overlap
              obtain ⟨w, wl, wr, support⟩ := glue keepLeft keepRight (a :: left) right leftSupported rs tails
              refine ⟨b :: w, ?_, ?_, ?_⟩
              · simp [bl, wl]
              · simp [br, wr]
              · intro c hc
                rcases List.mem_cons.mp hc with eq | rest
                · subst c
                  exact Or.inr br
                · exact support c rest
          | true =>
              have both : a :: left.filter keepRight = b :: right.filter keepLeft := by
                simpa only [List.filter_cons, ar, bl, if_true] using overlap
              obtain ⟨head, tail⟩ := List.cons.inj both
              obtain ⟨w, wl, wr, support⟩ := glue keepLeft keepRight left right ls rs tail
              refine ⟨a :: w, ?_, ?_, ?_⟩
              · simp [al, wl]
              · rw [List.filter_cons, if_pos ar, wr, head]
              · intro c hc
                rcases List.mem_cons.mp hc with eq | rest
                · subst c
                  exact Or.inl al
                · exact support c rest
termination_by left.length + right.length
decreasing_by
  all_goals
    simp only [List.length_cons]
    omega

theorem gluing_iff {A : Type*} (keepLeft keepRight : A → Bool)
    (left right : List A)
    (leftSupported : ∀ a ∈ left, keepLeft a = true)
    (rightSupported : ∀ a ∈ right, keepRight a = true) :
    (∃ word : List A, word.filter keepLeft = left ∧ word.filter keepRight = right ∧
      ∀ a ∈ word, keepLeft a = true ∨ keepRight a = true) ↔
    left.filter keepRight = right.filter keepLeft := by
  constructor
  · rintro ⟨w, rfl, rfl, support⟩
    rw [List.filter_filter, List.filter_filter]
    simp only [Bool.and_comm]
  · exact glue keepLeft keepRight left right leftSupported rightSupported

/-- In a growing family with the running-intersection property, only the
projection onto the parent overlap is needed to add the next word. -/
theorem extend_at_parent {A Index : Type*}
    (oldUnion newView : A → Bool) (view : Index → A → Bool)
    (record : Index → List A) (current newWord : List A) (parent : Index)
    (viewSubset : ∀ i a, view i a = true → oldUnion a = true)
    (currentSupported : ∀ a ∈ current, oldUnion a = true)
    (newSupported : ∀ a ∈ newWord, newView a = true)
    (realizes : ∀ i, current.filter (view i) = record i)
    (separator : ∀ a, newView a = true → oldUnion a = view parent a)
    (compatible : (record parent).filter newView = newWord.filter (view parent)) :
    ∃ word : List A, (∀ i, word.filter (view i) = record i) ∧
      word.filter newView = newWord ∧
      ∀ a ∈ word, oldUnion a = true ∨ newView a = true := by
  have initial : current.filter newView = (record parent).filter newView := by
    rw [← realizes parent, List.filter_filter]
    apply List.filter_congr
    intro a ha
    cases h : newView a with
    | false => simp
    | true =>
        have present : view parent a = true := (separator a h).symm.trans (currentSupported a ha)
        simp [present]
  have last : newWord.filter (view parent) = newWord.filter oldUnion := by
    apply List.filter_congr
    intro a ha
    exact (separator a (newSupported a ha)).symm
  obtain ⟨word, old, new, support⟩ :=
    glue oldUnion newView current newWord currentSupported newSupported (initial.trans (compatible.trans last))
  refine ⟨word, ?_, new, support⟩
  intro i
  rw [← realizes i, ← old, List.filter_filter]
  apply List.filter_congr
  intro a _
  cases h : view i a with
  | false => simp
  | true => simp [viewSubset i a h]

end PvsNP.ScheduleProjectionGluing

theorem solution {A Index : Type} (oldUnion newView : A → Bool) (view : Index → A → Bool)
    (record : Index → List A) (current newWord : List A) (parent : Index)
    (viewSubset : ∀ i a, view i a = true → oldUnion a = true)
    (currentSupported : ∀ a ∈ current, oldUnion a = true)
    (newSupported : ∀ a ∈ newWord, newView a = true)
    (realizes : ∀ i, current.filter (view i) = record i)
    (separator : ∀ a, newView a = true → oldUnion a = view parent a)
    (compatible : (record parent).filter newView = newWord.filter (view parent)) :
    ∃ word : List A, (∀ i, word.filter (view i) = record i) ∧
      word.filter newView = newWord ∧
      ∀ a ∈ word, oldUnion a = true ∨ newView a = true := by
  exact PvsNP.ScheduleProjectionGluing.extend_at_parent oldUnion newView view record current newWord parent viewSubset currentSupported newSupported realizes separator compatible
