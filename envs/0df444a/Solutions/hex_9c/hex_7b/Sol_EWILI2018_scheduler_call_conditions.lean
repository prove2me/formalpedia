-- Prove2me | solution 1 for EWILI2018.scheduler_call_conditions
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T02:07:21.163468+00:00
-- url     : https://prove2.me/submissions/14b793e8-3583-4658-8a68-1bd3cd3f848d

import Definitions.hex_df.hex_5f.Def_EWILI2018_SchedulerSpec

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

private theorem preemptionRunnable_stay (u : List SchedulerSpecEvent) (q : SchedulerSpecState)
    (hrun : schedulerSpec.runFrom .preemptionRunnable u = some q)
    (hno : .schedSwitchPreempt ∉ u) : q = .preemptionRunnable := by
  induction u generalizing q with
  | nil => exact (Option.some.inj hrun).symm
  | cons a rest ih =>
    simp only [List.mem_cons, not_or] at hno
    erw [runFrom_cons schedulerSpec] at hrun
    cases a with
    | scheduleEntry =>
      exact ih q hrun hno.2
    | schedSwitchPreempt =>
      exact (hno.1 rfl).elim
    | schedWaking | schedNeedResched | schedSwitchIn
    | schedSetStateSleepable | schedSetStateRunnable | schedSwitchSuspend =>
      simp [schedulerSpec] at hrun

/-- Section 5 (pp. 4–5): from `running`, `schedule_entry` is blocked; leaving `running` requires
`sched_set_state_sleepable` (reversible without calling the scheduler) or `sched_need_resched`
(which forces `sched_switch_preempt` before returning to `running`). -/
theorem _root_.solution :
    schedulerSpec.δ .scheduleEntry .running = none ∧
    (∀ e : SchedulerSpecEvent,
      (schedulerSpec.δ e .running).isSome = true ↔
        e = .schedSetStateSleepable ∨ e = .schedNeedResched) ∧
    (∀ u : List SchedulerSpecEvent, ∀ q : SchedulerSpecState,
      schedulerSpec.runFrom .running u = some q →
      (schedulerSpec.δ .scheduleEntry q).isSome = true →
      ∃ e rest, u = e :: rest ∧ (e = .schedSetStateSleepable ∨ e = .schedNeedResched)) ∧
    (schedulerSpec.δ .schedSetStateSleepable .running = some .sleepable ∧
      (schedulerSpec.δ .scheduleEntry .sleepable).isSome = true ∧
      schedulerSpec.runFrom .sleepable [.schedSetStateRunnable] = some .running ∧
      SchedulerSpecEvent.scheduleEntry ∉ ([.schedSetStateRunnable] : List SchedulerSpecEvent)) ∧
    (schedulerSpec.δ .schedNeedResched .running = some .preemptionRunnable ∧
      (schedulerSpec.δ .scheduleEntry .preemptionRunnable).isSome = true ∧
      ∀ u : List SchedulerSpecEvent,
        schedulerSpec.runFrom .preemptionRunnable u = some .running →
        .schedSwitchPreempt ∈ u) := by
  have step_iff : ∀ e : SchedulerSpecEvent,
      (schedulerSpec.δ e .running).isSome = true ↔
        e = .schedSetStateSleepable ∨ e = .schedNeedResched := by
    intro e
    cases e <;> decide
  refine ⟨rfl, step_iff, ?_, ⟨rfl, rfl, rfl, by decide⟩, ⟨rfl, rfl, ?_⟩⟩
  · intro u q hrun hen
    cases u with
    | nil =>
      have hq : SchedulerSpecState.running = q := Option.some.inj hrun
      subst hq
      simp [schedulerSpec] at hen
    | cons e rest =>
      erw [runFrom_cons schedulerSpec] at hrun
      have his : (schedulerSpec.δ e .running).isSome = true := by
        cases hd : schedulerSpec.δ e .running with
        | none => erw [hd] at hrun; cases hrun
        | some _ => rfl
      exact ⟨e, rest, rfl, (step_iff e).mp his⟩
  · intro u hrun
    by_contra hno
    have hq := preemptionRunnable_stay u .running hrun hno
    cases hq

end EWILI2018
