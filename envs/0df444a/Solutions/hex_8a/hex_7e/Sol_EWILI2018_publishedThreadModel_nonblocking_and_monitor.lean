-- Prove2me | solution 1 for EWILI2018.publishedThreadModel_nonblocking_and_monitor
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T02:07:24.104489+00:00
-- url     : https://prove2.me/submissions/210aa1c2-1ffc-429f-b213-5800ccb022f7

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



/-! Correctness of the SEFM 2019 table-driven automaton monitor (Figures 4–6, 8),
together with the Wake-up In Preemptive (WIP) worked example. -/

namespace LinuxRV

open RamadgeWonham.Shared

private theorem fold_none {α : Type} (G : Generator α) (w : List α) :
    w.foldl (fun o e ↦ o.bind (G.δ e)) none = none := by
  induction w with
  | nil => rfl
  | cons _ w ih => exact ih

private theorem runFrom_cons {α : Type} (G : Generator α) (q : G.Q) (a : α) (w : List α) :
    G.runFrom q (a :: w) = (G.δ a q).bind (fun r ↦ G.runFrom r w) := by
  unfold Generator.runFrom
  simp only [List.foldl_cons, Option.bind_some]
  cases G.δ a q with
  | none => exact fold_none G w
  | some _ => rfl

/-- Each cell of the compiled transition matrix stores the encoded source successor or -1. -/
theorem compileTable_cell {α : Type} {n m : Nat} (G : Generator α)
    (states : G.Q ≃ Fin n) (events : α ≃ Fin m) (q : G.Q) (e : α) :
    (compileTable G states events)[states q][events e] = encodeNext states (G.δ e q) := by
  simp [compileTable]

private theorem decodeCell_encodeNext {σ : Type} {n : Nat}
    (states : σ ≃ Fin n) (o : Option σ) :
    decodeCell (encodeNext states o) = o.map states := by
  cases o with
  | none => simp [encodeNext, decodeCell]
  | some q => simp [encodeNext, decodeCell, (states q).isLt]

private theorem scan_ok_iff {α : Type} {n m : Nat} (G : Generator α)
    (states : G.Q ≃ Fin n) (events : α ≃ Fin m)
    (trace : List α) (p q : G.Q) (offset : Nat) :
    scan (compileTable G states events) (states p) offset (trace.map events) = .ok (states q) ↔
      G.runFrom p trace = some q := by
  induction trace generalizing p offset with
  | nil =>
    simp only [List.map_nil, scan, Generator.runFrom, List.foldl_nil, Except.ok.injEq,
      Option.some.injEq, states.injective.eq_iff]
  | cons a rest ih =>
    simp only [List.map_cons, scan, compileTable_cell, decodeCell_encodeNext, runFrom_cons]
    cases h : G.δ a p with
    | none => simp
    | some p' => exact ih p' (offset + 1)

private theorem scan_error_iff {α : Type} {n m : Nat} (G : Generator α)
    (states : G.Q ≃ Fin n) (events : α ≃ Fin m)
    (trace : List α) (p q : G.Q) (e : α) (offset i : Nat) :
    scan (compileTable G states events) (states p) offset (trace.map events) =
        .error (i, states q, events e) ↔
      ∃ pre post, trace = pre ++ e :: post ∧ offset + pre.length = i ∧
        G.runFrom p pre = some q ∧ G.δ e q = none := by
  induction trace generalizing p offset with
  | nil =>
    simp [scan]
  | cons a rest ih =>
    simp only [List.map_cons, scan, compileTable_cell, decodeCell_encodeNext]
    cases h : G.δ a p with
    | none =>
      simp only [Option.map_none, Except.error.injEq, Prod.mk.injEq,
        states.injective.eq_iff, events.injective.eq_iff]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨[], rest, rfl, Nat.add_zero offset, rfl, h⟩
      · rintro ⟨_ | ⟨b, pre⟩, post, htr, hlen, hrun, _⟩
        · simp only [List.nil_append, List.cons.injEq] at htr
          simp only [Generator.runFrom, List.foldl_nil, Option.some.injEq] at hrun
          simp only [List.length_nil, Nat.add_zero] at hlen
          exact ⟨hlen, hrun, htr.1⟩
        · simp only [List.cons_append, List.cons.injEq] at htr
          obtain ⟨rfl, _⟩ := htr
          rw [runFrom_cons, h] at hrun
          cases hrun
    | some p' =>
      simp only [Option.map_some, ih p' (offset + 1)]
      constructor
      · rintro ⟨pre, post, rfl, hlen, hrun, hnone⟩
        refine ⟨a :: pre, post, rfl, ?_, ?_, hnone⟩
        · simp only [List.length_cons]
          omega
        · rw [runFrom_cons, h]
          exact hrun
      · rintro ⟨_ | ⟨b, pre⟩, post, htr, hlen, hrun, hnone⟩
        · simp only [List.nil_append, List.cons.injEq] at htr
          simp only [Generator.runFrom, List.foldl_nil, Option.some.injEq] at hrun
          obtain ⟨rfl, _⟩ := htr
          subst hrun
          rw [h] at hnone
          cases hnone
        · simp only [List.cons_append, List.cons.injEq] at htr
          obtain ⟨rfl, rfl⟩ := htr
          refine ⟨pre, post, rfl, ?_, ?_, hnone⟩
          · simp only [List.length_cons] at hlen
            omega
          · rw [runFrom_cons, h] at hrun
            exact hrun

/-- The table-driven monitor reaches the encoded source state on every legal trace and
identifies the zero-based position, state, and event of the first undefined transition. -/
theorem monitor_correct {α : Type} {n m : Nat} (G : Generator α)
    (states : G.Q ≃ Fin n) (events : α ≃ Fin m) (trace : List α) :
    (∀ q, monitor G states events trace = .ok (states q) ↔ G.run trace = some q) ∧
    (∀ i q e, monitor G states events trace = .error (i, states q, events e) ↔
      ∃ pre post, trace = pre ++ e :: post ∧ pre.length = i ∧
        G.run pre = some q ∧ G.δ e q = none) := by
  refine ⟨fun q ↦ scan_ok_iff G states events trace G.q0 q 0, fun i q e ↦ ?_⟩
  simpa [monitor, Generator.run, Nat.zero_add] using
    scan_error_iff G states events trace G.q0 q e 0 i

end LinuxRV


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


private theorem local_cons {α : Type} (H : Generator α) (f : KernelEvent → Option α)
    (q : H.Q) (e : KernelEvent) (w : List KernelEvent) :
    H.runFrom q ((e :: w).filterMap f) =
      (localStep H q (f e)).bind (fun u ↦ H.runFrom u (w.filterMap f)) := by
  cases hf : f e <;> simp [hf, localStep, runFrom_cons]

private theorem publishedThreadModel_runFrom_iff (w : List KernelEvent) (p q : ThreadModelState) :
    publishedThreadModel.runFrom p w = some q ↔
      needReschedGen.runFrom p.1 (w.filterMap needReschedView) = some q.1 ∧
      sleepRunGen.runFrom p.2.1 (w.filterMap sleepRunView) = some q.2.1 ∧
      schedContextGen.runFrom p.2.2.1 (w.filterMap schedContextView) = some q.2.2.1 ∧
      schedulerSpec.runFrom p.2.2.2 (w.filterMap schedulerSpecView) = some q.2.2.2 := by
  induction w generalizing p with
  | nil =>
    rcases p with ⟨p1, p2, p3, p4⟩
    rcases q with ⟨q1, q2, q3, q4⟩
    change some (p1, p2, p3, p4) = some (q1, q2, q3, q4) ↔
      some p1 = some q1 ∧ some p2 = some q2 ∧ some p3 = some q3 ∧ some p4 = some q4
    simp
  | cons e rest ih =>
    erw [runFrom_cons publishedThreadModel p e rest,
      local_cons needReschedGen needReschedView p.1 e rest,
      local_cons sleepRunGen sleepRunView p.2.1 e rest,
      local_cons schedContextGen schedContextView p.2.2.1 e rest,
      local_cons schedulerSpec schedulerSpecView p.2.2.2 e rest]
    change ((do
      let n ← localStep needReschedGen p.1 (needReschedView e)
      let sr ← localStep sleepRunGen p.2.1 (sleepRunView e)
      let sc ← localStep schedContextGen p.2.2.1 (schedContextView e)
      let sp ← localStep schedulerSpec p.2.2.2 (schedulerSpecView e)
      pure (n, sr, sc, sp)) : Option ThreadModelState).bind _ = _ ↔ _
    cases localStep needReschedGen p.1 (needReschedView e) <;>
      cases localStep sleepRunGen p.2.1 (sleepRunView e) <;>
      cases localStep schedContextGen p.2.2.1 (schedContextView e) <;>
      cases localStep schedulerSpec p.2.2.2 (schedulerSpecView e) <;>
      first | exact ih _ | simp [Option.bind]

private def reachInvBool (q : ThreadModelState) : Bool :=
  match q.2.1, q.2.2.2 with
  | .runnable, .sleepable => false
  | .runnable, .preemptionSleepable => false
  | .runnable, .suspending => false
  | .sleepable, .preemptionToRunnable => false
  | _, _ => true

private theorem reachInvBool_iff (q : ThreadModelState) :
    reachInvBool q = true ↔
      (q.2.1 = .runnable →
        q.2.2.2 ≠ .sleepable ∧ q.2.2.2 ≠ .preemptionSleepable ∧ q.2.2.2 ≠ .suspending) ∧
      (q.2.1 = .sleepable → q.2.2.2 ≠ .preemptionToRunnable) := by
  rcases q with ⟨⟨⟩, qs, qc, qp⟩
  cases qs <;> cases qc <;> cases qp <;> decide

private theorem reachInv_step_bool :
    ∀ (e : KernelEvent) (p : ThreadModelState),
      (!reachInvBool p || ((publishedThreadModel.δ e p).map reachInvBool).getD true) = true := by
  intro e ⟨⟨⟩, ps, pc, pp⟩
  cases e <;> cases ps <;> cases pc <;> cases pp <;> rfl

private theorem reachInv_step (e : KernelEvent) (p q : ThreadModelState)
    (hp : reachInvBool p = true) (hstep : publishedThreadModel.δ e p = some q) :
    reachInvBool q = true := by
  have h := reachInv_step_bool e p
  rw [hp, hstep] at h
  exact h

private theorem reachInv_runFrom (w : List KernelEvent) (p q : ThreadModelState)
    (hp : reachInvBool p = true) (hrun : publishedThreadModel.runFrom p w = some q) :
    reachInvBool q = true := by
  induction w generalizing p with
  | nil =>
    have hpq : p = q := Option.some.inj hrun
    exact hpq ▸ hp
  | cons e rest ih =>
    erw [runFrom_cons publishedThreadModel p e rest] at hrun
    obtain ⟨u, hstep, htail⟩ := Option.bind_eq_some_iff.mp hrun
    exact ih u (reachInv_step e p u hp hstep) htail

private theorem reach_witness (q : ThreadModelState) (hq : reachInvBool q = true) :
    ∃ w : List KernelEvent, publishedThreadModel.run w = some q := by
  rcases q with ⟨⟨⟩, qs, qc, qp⟩
  cases qs <;> cases qc <;> cases qp
  · exact ⟨[], rfl⟩
  · exact ⟨[.schedSwitchIn], rfl⟩
  · exact ⟨[.schedWaking, .schedSwitchIn, .schedSetStateSleepable], rfl⟩
  · exact ⟨[.schedSwitchIn, .schedNeedResched], rfl⟩
  · exact ⟨[.schedWaking, .schedSwitchIn, .schedSetStateSleepable, .schedNeedResched], rfl⟩
  · cases hq
  · exact ⟨[.schedWaking, .schedSwitchIn, .schedSetStateSleepable, .scheduleEntry, .scheduleExit], rfl⟩
  · exact ⟨[.scheduleEntry], rfl⟩
  · exact ⟨[.scheduleEntry, .schedSwitchIn], rfl⟩
  · exact ⟨[.scheduleEntry, .schedWaking, .schedSwitchIn, .schedSetStateSleepable], rfl⟩
  · exact ⟨[.scheduleEntry, .schedSwitchIn, .schedNeedResched], rfl⟩
  · exact ⟨[.scheduleEntry, .schedWaking, .schedSwitchIn, .schedSetStateSleepable, .schedNeedResched], rfl⟩
  · cases hq
  · exact ⟨[.schedWaking, .schedSwitchIn, .schedSetStateSleepable, .scheduleEntry], rfl⟩
  · exact ⟨[.schedWaking], rfl⟩
  · exact ⟨[.schedWaking, .schedSwitchIn], rfl⟩
  · cases hq
  · exact ⟨[.schedWaking, .schedSwitchIn, .schedNeedResched], rfl⟩
  · cases hq
  · exact ⟨[.schedWaking, .schedSwitchIn, .schedSetStateSleepable, .schedNeedResched, .schedWaking], rfl⟩
  · cases hq
  · exact ⟨[.scheduleEntry, .schedWaking], rfl⟩
  · exact ⟨[.scheduleEntry, .schedWaking, .schedSwitchIn], rfl⟩
  · cases hq
  · exact ⟨[.scheduleEntry, .schedWaking, .schedSwitchIn, .schedNeedResched], rfl⟩
  · cases hq
  · exact ⟨[.scheduleEntry, .schedWaking, .schedSwitchIn, .schedSetStateSleepable, .schedNeedResched, .schedWaking], rfl⟩
  · cases hq

/-- Sections 3 and 4.2: component-wise run projection, reachability of every state in Figure 4,
and exact characterization of the 20 reachable states in the 4-automaton product. -/
theorem publishedThreadModel_languages_and_reachability :
    (∀ (w : List KernelEvent) (q : ThreadModelState),
      publishedThreadModel.run w = some q ↔
        needReschedGen.run (w.filterMap needReschedView) = some q.1 ∧
        sleepRunGen.run (w.filterMap sleepRunView) = some q.2.1 ∧
        schedContextGen.run (w.filterMap schedContextView) = some q.2.2.1 ∧
        schedulerSpec.run (w.filterMap schedulerSpecView) = some q.2.2.2) ∧
    (∀ qp : SchedulerSpecState, ∃ u : List SchedulerSpecEvent, schedulerSpec.run u = some qp) ∧
    (∀ q : ThreadModelState,
      (∃ w : List KernelEvent, publishedThreadModel.run w = some q) ↔
        (q.2.1 = .runnable →
          q.2.2.2 ≠ .sleepable ∧ q.2.2.2 ≠ .preemptionSleepable ∧ q.2.2.2 ≠ .suspending) ∧
        (q.2.1 = .sleepable → q.2.2.2 ≠ .preemptionToRunnable)) := by
  refine ⟨fun w q ↦ publishedThreadModel_runFrom_iff w publishedThreadModel.q0 q, ?_, ?_⟩
  · intro qp
    cases qp
    · exact ⟨[], rfl⟩
    · exact ⟨[.schedSwitchIn], rfl⟩
    · exact ⟨[.schedSwitchIn, .schedSetStateSleepable], rfl⟩
    · exact ⟨[.schedSwitchIn, .schedNeedResched], rfl⟩
    · exact ⟨[.schedSwitchIn, .schedSetStateSleepable, .schedNeedResched], rfl⟩
    · exact ⟨[.schedSwitchIn, .schedSetStateSleepable, .schedNeedResched, .schedWaking], rfl⟩
    · exact ⟨[.schedSwitchIn, .schedSetStateSleepable, .scheduleEntry], rfl⟩
  · intro q
    rw [← reachInvBool_iff q]
    constructor
    · rintro ⟨w, hw⟩
      exact reachInv_runFrom w publishedThreadModel.q0 q rfl hw
    · exact reach_witness q

/-! ### Main Goal Theorem: Nonblocking supervisory composition and monitor soundness -/

private theorem return_to_marked (q : ThreadModelState) (hq : reachInvBool q = true) :
    ∃ u : List KernelEvent, publishedThreadModel.runFrom q u = some publishedThreadModel.q0 := by
  rcases q with ⟨⟨⟩, qs, qc, qp⟩
  cases qs <;> cases qc <;> cases qp
  · exact ⟨[], rfl⟩
  · exact ⟨[.schedNeedResched, .schedSwitchPreempt], rfl⟩
  · exact ⟨[.scheduleEntry, .scheduleExit, .schedSwitchSuspend], rfl⟩
  · exact ⟨[.schedSwitchPreempt], rfl⟩
  · exact ⟨[.schedSwitchIn, .scheduleEntry, .scheduleExit, .schedSwitchSuspend], rfl⟩
  · cases hq
  · exact ⟨[.schedSwitchSuspend], rfl⟩
  · exact ⟨[.scheduleExit], rfl⟩
  · exact ⟨[.schedNeedResched, .scheduleExit, .schedSwitchPreempt], rfl⟩
  · exact ⟨[.scheduleExit, .scheduleEntry, .scheduleExit, .schedSwitchSuspend], rfl⟩
  · exact ⟨[.scheduleExit, .schedSwitchPreempt], rfl⟩
  · exact ⟨[.scheduleExit, .schedSwitchIn, .scheduleEntry, .scheduleExit, .schedSwitchSuspend], rfl⟩
  · cases hq
  · exact ⟨[.scheduleExit, .schedSwitchSuspend], rfl⟩
  · exact ⟨[.schedSwitchIn, .schedSetStateSleepable, .scheduleEntry, .scheduleExit, .schedSwitchSuspend], rfl⟩
  · exact ⟨[.schedSetStateSleepable, .scheduleEntry, .scheduleExit, .schedSwitchSuspend], rfl⟩
  · cases hq
  · exact ⟨[.schedSwitchPreempt, .schedSwitchIn, .schedSetStateSleepable, .scheduleEntry, .scheduleExit, .schedSwitchSuspend], rfl⟩
  · cases hq
  · exact ⟨[.schedSwitchIn, .schedSetStateSleepable, .scheduleEntry, .scheduleExit, .schedSwitchSuspend], rfl⟩
  · cases hq
  · exact ⟨[.scheduleExit, .schedSwitchIn, .schedSetStateSleepable, .scheduleEntry, .scheduleExit, .schedSwitchSuspend], rfl⟩
  · exact ⟨[.schedSetStateSleepable, .scheduleExit, .scheduleEntry, .scheduleExit, .schedSwitchSuspend], rfl⟩
  · cases hq
  · exact ⟨[.scheduleExit, .schedSwitchPreempt, .schedSwitchIn, .schedSetStateSleepable, .scheduleEntry, .scheduleExit, .schedSwitchSuspend], rfl⟩
  · cases hq
  · exact ⟨[.scheduleExit, .schedSwitchIn, .schedSetStateSleepable, .scheduleEntry, .scheduleExit, .schedSwitchSuspend], rfl⟩
  · cases hq

private theorem localStep_none_iff {α : Type} (H : Generator α) (q : H.Q) (o : Option α) :
    localStep H q o = none ↔ ∃ a, o = some a ∧ H.δ a q = none := by
  cases o with
  | none => simp [localStep]
  | some a => simp [localStep]

private theorem publishedThreadModel_blocked_iff (q : ThreadModelState) (e : KernelEvent) :
    publishedThreadModel.δ e q = none ↔
      (∃ a, needReschedView e = some a ∧ needReschedGen.δ a q.1 = none) ∨
      (∃ a, sleepRunView e = some a ∧ sleepRunGen.δ a q.2.1 = none) ∨
      (∃ a, schedContextView e = some a ∧ schedContextGen.δ a q.2.2.1 = none) ∨
      (∃ a, schedulerSpecView e = some a ∧ schedulerSpec.δ a q.2.2.2 = none) := by
  erw [← localStep_none_iff needReschedGen q.1 (needReschedView e),
    ← localStep_none_iff sleepRunGen q.2.1 (sleepRunView e),
    ← localStep_none_iff schedContextGen q.2.2.1 (schedContextView e),
    ← localStep_none_iff schedulerSpec q.2.2.2 (schedulerSpecView e)]
  unfold publishedThreadModel
  dsimp only
  cases localStep needReschedGen q.1 (needReschedView e) <;>
    cases localStep sleepRunGen q.2.1 (sleepRunView e) <;>
    cases localStep schedContextGen q.2.2.1 (schedContextView e) <;>
    cases localStep schedulerSpec q.2.2.2 (schedulerSpecView e) <;>
    simp [Option.bind]

/-- Main EWILI 2018 theorem: the composed four-automaton thread model is Ramadge–Wonham
nonblocking, and its table-driven monitor accepts precisely the intersection of the four
projected languages while localizing any first failure to a blocked component transition. -/
theorem _root_.solution (w : List KernelEvent) :
    (w ∈ publishedThreadModel.L → ∃ u : List KernelEvent, w ++ u ∈ publishedThreadModel.Lm) ∧
    ((∃ q, LinuxRV.monitor publishedThreadModel threadModelStateEnum kernelEventEnum w = .ok q) ↔
      w.filterMap needReschedView ∈ needReschedGen.L ∧
      w.filterMap sleepRunView ∈ sleepRunGen.L ∧
      w.filterMap schedContextView ∈ schedContextGen.L ∧
      w.filterMap schedulerSpecView ∈ schedulerSpec.L) ∧
    (∀ i q e,
      LinuxRV.monitor publishedThreadModel threadModelStateEnum kernelEventEnum w =
        .error (i, threadModelStateEnum q, kernelEventEnum e) ↔
      ∃ pre post, w = pre ++ e :: post ∧ pre.length = i ∧
        publishedThreadModel.run pre = some q ∧
        ((∃ a, needReschedView e = some a ∧ needReschedGen.δ a q.1 = none) ∨
         (∃ a, sleepRunView e = some a ∧ sleepRunGen.δ a q.2.1 = none) ∨
         (∃ a, schedContextView e = some a ∧ schedContextGen.δ a q.2.2.1 = none) ∨
         (∃ a, schedulerSpecView e = some a ∧ schedulerSpec.δ a q.2.2.2 = none))) := by
  have hmc := LinuxRV.monitor_correct publishedThreadModel threadModelStateEnum kernelEventEnum w
  refine ⟨?_, ?_, ?_⟩
  · intro hw
    obtain ⟨q, hrun⟩ := Option.isSome_iff_exists.mp hw
    have hinv := reachInv_runFrom w publishedThreadModel.q0 q rfl hrun
    obtain ⟨u, hu⟩ := return_to_marked q hinv
    refine ⟨u, publishedThreadModel.q0, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
    change publishedThreadModel.runFrom publishedThreadModel.q0 (w ++ u) =
      some publishedThreadModel.q0
    rw [runFrom_append]
    change ((publishedThreadModel.run w).bind (fun r ↦ publishedThreadModel.runFrom r u)) =
      some publishedThreadModel.q0
    rw [hrun]
    exact hu
  · constructor
    · rintro ⟨fid, hok⟩
      obtain ⟨q, rfl⟩ := threadModelStateEnum.surjective fid
      have hrun := (hmc.1 q).mp hok
      obtain ⟨h1, h2, h3, h4⟩ :=
        (publishedThreadModel_runFrom_iff w publishedThreadModel.q0 q).mp hrun
      exact ⟨Option.isSome_iff_exists.mpr ⟨q.1, h1⟩,
        Option.isSome_iff_exists.mpr ⟨q.2.1, h2⟩,
        Option.isSome_iff_exists.mpr ⟨q.2.2.1, h3⟩,
        Option.isSome_iff_exists.mpr ⟨q.2.2.2, h4⟩⟩
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨q1, hq1⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨q2, hq2⟩ := Option.isSome_iff_exists.mp h2
      obtain ⟨q3, hq3⟩ := Option.isSome_iff_exists.mp h3
      obtain ⟨q4, hq4⟩ := Option.isSome_iff_exists.mp h4
      refine ⟨threadModelStateEnum (q1, q2, q3, q4), (hmc.1 (q1, q2, q3, q4)).mpr ?_⟩
      exact (publishedThreadModel_runFrom_iff w publishedThreadModel.q0 (q1, q2, q3, q4)).mpr
        ⟨hq1, hq2, hq3, hq4⟩
  · intro i q e
    erw [hmc.2 i q e]
    constructor
    · rintro ⟨pre, post, rfl, hlen, hrun, hnone⟩
      exact ⟨pre, post, rfl, hlen, hrun, (publishedThreadModel_blocked_iff q e).mp hnone⟩
    · rintro ⟨pre, post, rfl, hlen, hrun, hblk⟩
      exact ⟨pre, post, rfl, hlen, hrun, (publishedThreadModel_blocked_iff q e).mpr hblk⟩


end EWILI2018
