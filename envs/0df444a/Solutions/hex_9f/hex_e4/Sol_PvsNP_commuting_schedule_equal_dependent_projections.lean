-- Prove2me | solution 1 for PvsNP.commuting_schedule_equal_dependent_projections
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T17:38:25.742181+00:00
-- url     : https://prove2.me/submissions/b4e86ec5-c60c-4803-8263-5a7228dc2436

import Mathlib

set_option autoImplicit false

namespace PvsNP.CommutingScheduleProjections

variable {A State : Type*} [DecidableEq A]

def pairWord (a b : A) (w : List A) : List A :=
  w.filter (fun x => decide (x = a ∨ x = b))

theorem pairWord_append (a b : A) (u v : List A) :
    pairWord a b (u ++ v) = pairWord a b u ++ pairWord a b v :=
  List.filter_append _ _

theorem pairWord_cons_kept {a b x : A} (kept : x = a ∨ x = b) (w : List A) :
    pairWord a b (x :: w) = x :: pairWord a b w := by
  simp [pairWord, kept]

theorem pairWord_cons_removed {a b x : A} (removed : ¬ (x = a ∨ x = b)) (w : List A) :
    pairWord a b (x :: w) = pairWord a b w := by
  simp [pairWord, removed]

def run (action : A → State → State) (w : List A) (s : State) : State :=
  w.foldl (fun state a => action a state) s

private theorem first_occurrence {a : A} {w : List A} (member : a ∈ w) :
    ∃ p s, w = p ++ a :: s ∧ a ∉ p := by
  induction w with
  | nil => simp at member
  | cons b rest ih =>
      by_cases equal : b = a
      · subst b
        exact ⟨[], rest, rfl, by simp⟩
      · have there : a ∈ rest := (List.mem_cons.mp member).resolve_left (Ne.symm equal)
        obtain ⟨p, s, split, fresh⟩ := ih there
        exact ⟨b :: p, s, by simp only [List.cons_append, split], by simp [fresh, Ne.symm equal]⟩

omit [DecidableEq A] in
private theorem pull_action (action : A → State → State) (a : A) (p s : List A)
    (commuting : ∀ b ∈ p, Function.Commute (action a) (action b)) (initial : State) :
    run action (p ++ a :: s) initial = run action (a :: (p ++ s)) initial := by
  induction p generalizing initial with
  | nil => rfl
  | cons b rest ih =>
      have passes : ∀ c ∈ rest, Function.Commute (action a) (action c) :=
        fun c hc => commuting c (List.mem_cons_of_mem _ hc)
      simp only [List.cons_append, run, List.foldl_cons]
      have routed := ih passes (action b initial)
      simp only [run, List.foldl_cons] at routed
      rw [routed, commuting b List.mem_cons_self initial]

private theorem pull_pair_word (I : A → A → Prop) (symmetric : ∀ ⦃a b⦄, I a b → I b a)
    (a u v : A) (dependent : ¬ I u v) (p s : List A)
    (fresh : a ∉ p) (commuting : ∀ b ∈ p, I a b) :
    pairWord u v (p ++ a :: s) = pairWord u v (a :: (p ++ s)) := by
  by_cases kept : a = u ∨ a = v
  · have noEarlier : pairWord u v p = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b seen
      have facts := List.mem_filter.mp seen
      have bInPair : b = u ∨ b = v := of_decide_eq_true facts.2
      have apart : b ≠ a := fun same => fresh (same ▸ facts.1)
      have commutes := commuting b facts.1
      rcases kept with au | av <;> rcases bInPair with bu | bv
      · exact apart (bu.trans au.symm)
      · exact dependent (by simpa only [au, bv] using commutes)
      · exact dependent (by simpa only [av, bu] using symmetric commutes)
      · exact apart (bv.trans av.symm)
    rw [pairWord_append, pairWord_cons_kept kept, pairWord_cons_kept kept, pairWord_append, noEarlier]
    rfl
  · rw [pairWord_append, pairWord_cons_removed kept, pairWord_cons_removed kept, pairWord_append]

/-- Equality of all dependent two-letter projections makes any two
schedules have the same effect under the specified commuting actions.
Taking the same letter twice supplies its unary projection. -/
theorem equal_dependent_projections_same_result (I : A → A → Prop)
    (symmetric : ∀ ⦃a b⦄, I a b → I b a) (irreflexive : ∀ a, ¬ I a a)
    (action : A → State → State)
    (commute : ∀ a b, I a b → Function.Commute (action a) (action b))
    (left right : List A)
    (same : ∀ a b, ¬ I a b → pairWord a b left = pairWord a b right)
    (initial : State) : run action left initial = run action right initial := by
  induction left generalizing right initial with
  | nil =>
      cases right with
      | nil => rfl
      | cons b rest =>
          have record := same b b (irreflexive b)
          simp [pairWord] at record
  | cons a tail ih =>
      have diag := same a a (irreflexive a)
      have present : a ∈ right := by
        have first : a ∈ pairWord a a (a :: tail) := by simp [pairWord]
        rw [diag] at first
        exact (List.mem_filter.mp first).1
      obtain ⟨p, s, split, fresh⟩ := first_occurrence present
      subst right
      have commutes : ∀ b ∈ p, I a b := by
        intro b inPrefix
        by_contra dependent
        have eq := same a b dependent
        have nonEmpty : b ∈ pairWord a b p :=
          List.mem_filter.mpr ⟨inPrefix, by simp⟩
        cases filtered : pairWord a b p with
        | nil => simp [filtered] at nonEmpty
        | cons first rest =>
            have firstIn : first ∈ p :=
              (List.mem_filter.mp (by rw [filtered]; simp : first ∈ pairWord a b p)).1
            have sameFirst : a = first := by
              change pairWord a b (a :: tail) = pairWord a b (p ++ (a :: s)) at eq
              have lead : pairWord a b (a :: tail) = a :: pairWord a b tail := by simp [pairWord]
              rw [lead, pairWord_append, filtered, List.cons_append] at eq
              exact (List.cons.inj eq).1
            exact fresh (sameFirst ▸ firstIn)
      have remaining : ∀ u v, ¬ I u v → pairWord u v tail = pairWord u v (p ++ s) := by
        intro u v dependent
        have eq := (same u v dependent).trans (pull_pair_word I symmetric a u v dependent p s fresh commutes)
        by_cases kept : a = u ∨ a = v
        · rw [pairWord_cons_kept kept, pairWord_cons_kept kept] at eq
          exact (List.cons.inj eq).2
        · rwa [pairWord_cons_removed kept, pairWord_cons_removed kept] at eq
      calc
        run action (a :: tail) initial = run action tail (action a initial) := rfl
        _ = run action (p ++ s) (action a initial) := ih (p ++ s) remaining _
        _ = run action (p ++ a :: s) initial := (pull_action action a p s
          (fun b hb => commute a b (commutes b hb)) initial).symm

end PvsNP.CommutingScheduleProjections

theorem solution {A State : Type} [DecidableEq A] (I : A → A → Prop)
    (symmetric : ∀ ⦃a b⦄, I a b → I b a) (irreflexive : ∀ a, ¬ I a a)
    (action : A → State → State)
    (commute : ∀ a b, I a b → Function.Commute (action a) (action b))
    (left right : List A)
    (same : ∀ a b, ¬ I a b →
      left.filter (fun x => decide (x = a ∨ x = b)) =
        right.filter (fun x => decide (x = a ∨ x = b)))
    (initial : State) :
    left.foldl (fun state a => action a state) initial =
      right.foldl (fun state a => action a state) initial := by
  exact PvsNP.CommutingScheduleProjections.equal_dependent_projections_same_result I symmetric irreflexive action commute left right same initial
