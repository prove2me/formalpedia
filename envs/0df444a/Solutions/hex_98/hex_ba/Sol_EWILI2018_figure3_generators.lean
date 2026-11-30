-- Prove2me | solution 1 for EWILI2018.figure3_generators
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T02:07:20.217067+00:00
-- url     : https://prove2.me/submissions/665747e5-4d7e-4d9e-8383-96596b226c4d

import Definitions.hex_f4.hex_d4.Def_EWILI2018_Generators

set_option autoImplicit false


namespace CassandrasLafortune

open RamadgeWonham.Shared

variable {α A B C : Type}

private theorem fold_none (G : Generator α) (w : List α) :
    w.foldl (fun o e ↦ o.bind (G.δ e)) none = none := by
  induction w with
  | nil => rfl
  | cons e w ih => exact ih

/-- Execute the first event, then continue from its successor if it exists. -/
theorem runFrom_cons (G : Generator α) (q : G.Q) (a : α) (w : List α) :
    G.runFrom q (a :: w) = (G.δ a q).bind (fun r ↦ G.runFrom r w) := by
  unfold Generator.runFrom
  simp only [List.foldl_cons, Option.bind_some]
  cases h : G.δ a q with
  | none => exact fold_none G w
  | some r => rfl

end CassandrasLafortune


namespace EWILI2018
open CassandrasLafortune RamadgeWonham.Shared

private theorem fold_none {α : Type} (G : Generator α) (w : List α) :
    w.foldl (fun o e ↦ o.bind (G.δ e)) none = none := by
  induction w with
  | nil => rfl
  | cons _ w ih => exact ih

private theorem runFrom_append {α : Type} (G : Generator α) (q : G.Q) (w u : List α) :
    G.runFrom q (w ++ u) = (G.runFrom q w).bind (fun r ↦ G.runFrom r u) := by
  unfold Generator.runFrom
  rw [List.foldl_append]
  cases h : w.foldl (fun o e ↦ o.bind (G.δ e)) (some q) with
  | none => exact fold_none G u
  | some r => rfl

/-! ### Milestone 1: Figure 3 plant generators -/

private theorem needResched_runFrom (q : NeedReschedState) (w : List NeedReschedEvent) :
    needReschedGen.runFrom q w = some .needResched := by
  induction w generalizing q with
  | nil => cases q; rfl
  | cons a rest ih =>
    erw [runFrom_cons needReschedGen q a rest]
    exact ih .needResched

private theorem sleepRun_pairs_ok (triggers : List SleepRunEvent)
    (ht : ∀ e ∈ triggers, e = .schedWaking ∨ e = .schedSetStateRunnable) :
    sleepRunGen.runFrom .sleepable
        (triggers.flatMap (fun e ↦ [e, .schedSetStateSleepable])) = some .sleepable := by
  induction triggers with
  | nil => rfl
  | cons e rest ih =>
    have he := ht e (by simp)
    have hrest : ∀ x ∈ rest, x = .schedWaking ∨ x = .schedSetStateRunnable :=
      fun x hx ↦ ht x (by simp [hx])
    rcases he with rfl | rfl
    · change sleepRunGen.runFrom .sleepable
          (.schedWaking :: .schedSetStateSleepable ::
            rest.flatMap (fun e ↦ [e, .schedSetStateSleepable])) = some .sleepable
      erw [runFrom_cons sleepRunGen, Option.bind_some, runFrom_cons sleepRunGen]
      exact ih hrest
    · change sleepRunGen.runFrom .sleepable
          (.schedSetStateRunnable :: .schedSetStateSleepable ::
            rest.flatMap (fun e ↦ [e, .schedSetStateSleepable])) = some .sleepable
      erw [runFrom_cons sleepRunGen, Option.bind_some, runFrom_cons sleepRunGen]
      exact ih hrest

private theorem sleepRun_shape :
    (w : List SleepRunEvent) → (q : SleepRunState) →
    sleepRunGen.runFrom .sleepable w = some q →
    match q with
    | .sleepable =>
        ∃ triggers : List SleepRunEvent,
          (∀ e ∈ triggers, e = .schedWaking ∨ e = .schedSetStateRunnable) ∧
          w = triggers.flatMap (fun e ↦ [e, .schedSetStateSleepable])
    | .runnable =>
        ∃ triggers : List SleepRunEvent,
          (∀ e ∈ triggers, e = .schedWaking ∨ e = .schedSetStateRunnable) ∧
          ∃ last, (last = .schedWaking ∨ last = .schedSetStateRunnable) ∧
            w = triggers.flatMap (fun e ↦ [e, .schedSetStateSleepable]) ++ [last]
  | [], q, h => by
      have hq : SleepRunState.sleepable = q := Option.some.inj h
      subst hq
      exact ⟨[], by simp, rfl⟩
  | [a], q, h => by
      erw [runFrom_cons sleepRunGen] at h
      cases a with
      | schedSetStateSleepable => simp [sleepRunGen] at h
      | schedWaking =>
        have hq : SleepRunState.runnable = q := Option.some.inj h
        subst hq
        exact ⟨[], by simp, .schedWaking, Or.inl rfl, rfl⟩
      | schedSetStateRunnable =>
        have hq : SleepRunState.runnable = q := Option.some.inj h
        subst hq
        exact ⟨[], by simp, .schedSetStateRunnable, Or.inr rfl, rfl⟩
  | a :: b :: rest, q, h => by
      erw [runFrom_cons sleepRunGen] at h
      have ha : a = .schedWaking ∨ a = .schedSetStateRunnable := by
        cases a with
        | schedWaking => exact Or.inl rfl
        | schedSetStateRunnable => exact Or.inr rfl
        | schedSetStateSleepable => simp [sleepRunGen] at h
      have h1 : sleepRunGen.runFrom .runnable (b :: rest) = some q := by
        rcases ha with rfl | rfl <;> exact h
      erw [runFrom_cons sleepRunGen] at h1
      have hb : b = .schedSetStateSleepable := by
        cases b with
        | schedSetStateSleepable => rfl
        | schedWaking => simp [sleepRunGen] at h1
        | schedSetStateRunnable => simp [sleepRunGen] at h1
      subst hb
      have h2 : sleepRunGen.runFrom .sleepable rest = some q := h1
      have sub := sleepRun_shape rest q h2
      cases q with
      | sleepable =>
        obtain ⟨triggers, ht, rfl⟩ := sub
        refine ⟨a :: triggers, ?_, rfl⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | hm
        · exact ha
        · exact ht e hm
      | runnable =>
        obtain ⟨triggers, ht, last, hlast, rfl⟩ := sub
        refine ⟨a :: triggers, ?_, last, hlast, rfl⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | hm
        · exact ha
        · exact ht e hm

private theorem schedContext_cycles_ok (n : Nat) :
    schedContextGen.runFrom .threadContext
        ((List.replicate n [.scheduleEntry, .scheduleExit]).flatten) = some .threadContext := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change schedContextGen.runFrom .threadContext
      (.scheduleEntry :: .scheduleExit ::
        (List.replicate n [.scheduleEntry, .scheduleExit]).flatten) = some .threadContext
    erw [runFrom_cons schedContextGen, Option.bind_some, runFrom_cons schedContextGen]
    exact ih

private theorem schedContext_shape :
    (w : List SchedContextEvent) → (q : SchedContextState) →
    schedContextGen.runFrom .threadContext w = some q →
    match q with
    | .threadContext =>
        ∃ n : Nat, w = (List.replicate n [.scheduleEntry, .scheduleExit]).flatten
    | .schedulingContext =>
        ∃ n : Nat,
          w = (List.replicate n [.scheduleEntry, .scheduleExit]).flatten ++ [.scheduleEntry]
  | [], q, h => by
      have hq : SchedContextState.threadContext = q := Option.some.inj h
      subst hq
      exact ⟨0, rfl⟩
  | [a], q, h => by
      erw [runFrom_cons schedContextGen] at h
      cases a with
      | scheduleExit => simp [schedContextGen] at h
      | scheduleEntry =>
        have hq : SchedContextState.schedulingContext = q := Option.some.inj h
        subst hq
        exact ⟨0, rfl⟩
  | a :: b :: rest, q, h => by
      erw [runFrom_cons schedContextGen] at h
      cases a with
      | scheduleExit => simp [schedContextGen] at h
      | scheduleEntry =>
        have h1 : schedContextGen.runFrom .schedulingContext (b :: rest) = some q := h
        erw [runFrom_cons schedContextGen] at h1
        cases b with
        | scheduleEntry => simp [schedContextGen] at h1
        | scheduleExit =>
          have h2 : schedContextGen.runFrom .threadContext rest = some q := h1
          have sub := schedContext_shape rest q h2
          cases q with
          | threadContext =>
            obtain ⟨n, rfl⟩ := sub
            exact ⟨n + 1, rfl⟩
          | schedulingContext =>
            obtain ⟨n, rfl⟩ := sub
            exact ⟨n + 1, rfl⟩

/-- Figure 3: exact generated and marked languages of all three plant generators. -/
theorem _root_.solution :
    (needReschedGen.L = Set.univ ∧ needReschedGen.Lm = Set.univ) ∧
    (∀ w : List SleepRunEvent,
      (w ∈ sleepRunGen.Lm ↔
        ∃ triggers : List SleepRunEvent,
          (∀ e ∈ triggers, e = .schedWaking ∨ e = .schedSetStateRunnable) ∧
          w = triggers.flatMap (fun e ↦ [e, .schedSetStateSleepable])) ∧
      (w ∈ sleepRunGen.L ↔
        ∃ triggers : List SleepRunEvent,
          (∀ e ∈ triggers, e = .schedWaking ∨ e = .schedSetStateRunnable) ∧
          (w = triggers.flatMap (fun e ↦ [e, .schedSetStateSleepable]) ∨
            ∃ last, (last = .schedWaking ∨ last = .schedSetStateRunnable) ∧
              w = triggers.flatMap (fun e ↦ [e, .schedSetStateSleepable]) ++ [last]))) ∧
    (∀ w : List SchedContextEvent,
      (w ∈ schedContextGen.Lm ↔
        ∃ n : Nat, w = (List.replicate n [.scheduleEntry, .scheduleExit]).flatten) ∧
      (w ∈ schedContextGen.L ↔
        ∃ n : Nat,
          w = (List.replicate n [.scheduleEntry, .scheduleExit]).flatten ∨
          w = (List.replicate n [.scheduleEntry, .scheduleExit]).flatten ++ [.scheduleEntry])) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · ext w
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    exact Option.isSome_iff_exists.mpr ⟨.needResched, needResched_runFrom .needResched w⟩
  · ext w
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨.needResched, needResched_runFrom .needResched w, rfl⟩⟩
  · intro w
    refine ⟨?_, ?_⟩
    · constructor
      · rintro ⟨q, hrun, hqm⟩
        have hq : q = .sleepable := hqm
        subst hq
        exact sleepRun_shape w .sleepable hrun
      · rintro ⟨triggers, ht, rfl⟩
        exact ⟨.sleepable, sleepRun_pairs_ok triggers ht, rfl⟩
    · change (sleepRunGen.run w).isSome = true ↔ _
      constructor
      · intro hs
        obtain ⟨q, hrun⟩ := Option.isSome_iff_exists.mp hs
        cases q with
        | sleepable =>
          obtain ⟨triggers, ht, hw⟩ := sleepRun_shape w .sleepable hrun
          exact ⟨triggers, ht, Or.inl hw⟩
        | runnable =>
          obtain ⟨triggers, ht, last, hlast, hw⟩ := sleepRun_shape w .runnable hrun
          exact ⟨triggers, ht, Or.inr ⟨last, hlast, hw⟩⟩
      · rintro ⟨triggers, ht, rfl | ⟨last, hlast, rfl⟩⟩
        · exact Option.isSome_iff_exists.mpr ⟨.sleepable, sleepRun_pairs_ok triggers ht⟩
        · refine Option.isSome_iff_exists.mpr ⟨.runnable, ?_⟩
          change sleepRunGen.runFrom sleepRunGen.q0 _ = some .runnable
          rw [runFrom_append]
          erw [sleepRun_pairs_ok triggers ht]
          rcases hlast with rfl | rfl <;> rfl
  · intro w
    refine ⟨?_, ?_⟩
    · constructor
      · rintro ⟨q, hrun, hqm⟩
        have hq : q = .threadContext := hqm
        subst hq
        exact schedContext_shape w .threadContext hrun
      · rintro ⟨n, rfl⟩
        exact ⟨.threadContext, schedContext_cycles_ok n, rfl⟩
    · change (schedContextGen.run w).isSome = true ↔ _
      constructor
      · intro hs
        obtain ⟨q, hrun⟩ := Option.isSome_iff_exists.mp hs
        cases q with
        | threadContext =>
          obtain ⟨n, hw⟩ := schedContext_shape w .threadContext hrun
          exact ⟨n, Or.inl hw⟩
        | schedulingContext =>
          obtain ⟨n, hw⟩ := schedContext_shape w .schedulingContext hrun
          exact ⟨n, Or.inr hw⟩
      · rintro ⟨n, rfl | rfl⟩
        · exact Option.isSome_iff_exists.mpr ⟨.threadContext, schedContext_cycles_ok n⟩
        · refine Option.isSome_iff_exists.mpr ⟨.schedulingContext, ?_⟩
          change schedContextGen.runFrom schedContextGen.q0 _ = some .schedulingContext
          rw [runFrom_append]
          erw [schedContext_cycles_ok n]
          rfl

end EWILI2018
