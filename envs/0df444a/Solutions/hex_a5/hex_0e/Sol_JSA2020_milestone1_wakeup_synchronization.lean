-- Prove2me | solution 1 for JSA2020.milestone1_wakeup_synchronization
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-28T15:28:57.759061+00:00
-- url     : https://prove2.me/submissions/d761c4f2-8c6a-4765-9b74-710fb5db58e7

import Definitions.hex_0a.hex_b4.Def_JSA2020_SyncModel
import Definitions.hex_6f.hex_d1.Def_JSA2020_WakeupM1
import Theorems.hex_1e.hex_48.Thm_JSA2020_milestone1_exact_reachability
import Theorems.hex_81.hex_00.Thm_JSA2020_milestone1_run_equivalence
import Theorems.hex_ca.hex_5c.Thm_JSA2020_milestone1_waking_iff
import Theorems.hex_b5.hex_1e.Thm_JSA2020_milestone1_need_resched_iff

open RamadgeWonham.Shared CassandrasLafortune
open JSA2020

private theorem run_append_event {α : Type} (G : Generator α) (w : List α) (a : α) :
    G.run (w ++ [a]) = (G.run w).bind (G.δ a) := by
  simp [Generator.run, Generator.runFrom, List.foldl_append]

/-- Parent Milestone 1 reduction: the four published conjuncts follow from the four
sub-milestones M1.1-M1.4. M1.5 and M1.6 are companion strengthenings of the final conjunct
(necessity witnesses for `S17` and `G06`), published and proved as separate theorems. -/
theorem solution :
    (∀ w : List WakeupSpecEvent,
      wakeupProduct.run w = (wakeupGuarded.run w).map withWakeupPhase) ∧
    (∀ (q : WakeupControls) (s : Phase),
      (∃ w : List WakeupSpecEvent, wakeupProduct.run w = some (q, s)) ↔
        wakeupPhaseOf q = s) ∧
    (∀ (w : List WakeupSpecEvent) (q : WakeupControls) (s : Phase) (a : Notification),
      wakeupProduct.run w = some (q, s) →
      ((w ++ [WakeupSpecEvent.notify a] : List WakeupSpecEvent) ∈ wakeupProduct.L ↔
        q.1 ≠ PreemptState.enabled ∧ q.2 ≠ IRQState.noIRQ)) ∧
    (∀ a : Notification,
      s02.run ([WakeupSpecEvent.irq IRQEvent.localDisable,
                WakeupSpecEvent.irq IRQEvent.hwDisable,
                WakeupSpecEvent.notify a] : List WakeupSpecEvent) = some Phase.disabled ∧
      s17.run ([IRQEvent.localDisable, IRQEvent.hwDisable] : List IRQEvent) = none ∧
      s02.run ([WakeupSpecEvent.preempt PreemptEvent.disable,
                WakeupSpecEvent.preempt PreemptEvent.disableSched,
                WakeupSpecEvent.notify a] : List WakeupSpecEvent) = some Phase.disabled ∧
      g06.run ([PreemptEvent.disable, PreemptEvent.disableSched] : List PreemptEvent) = none) := by
  obtain ⟨_, _, _, _, hrunmap, _, _⟩ := milestone1_run_equivalence
  have hrun : ∀ w : List WakeupSpecEvent,
      wakeupProduct.run w = (wakeupGuarded.run w).map withWakeupPhase := by
    intro w
    change wakeupProduct.run w = (wakeupGuarded.run w).map withWakeupPhase
    exact hrunmap w
  have hreach := milestone1_exact_reachability.1
  refine ⟨hrun, ?_, ?_, ?_⟩
  · intro q s
    have h : (∃ w : List WakeupSpecEvent, wakeupProduct.run w = some (q, s)) ↔
        s = wakeupPhaseOf q := by
      simpa [wakeupReachable, wakeupConsistent] using hreach (q, s)
    exact h.trans ⟨Eq.symm, Eq.symm⟩
  · intro w q s a h
    have hreach' : wakeupReachable (q, s) := ⟨w, h⟩
    change (wakeupProduct.run (w ++ [WakeupSpecEvent.notify a])).isSome = true ↔
      wakeupGuard (q, s).1
    rw [run_append_event, h]
    change ((wakeupProduct.δ (WakeupSpecEvent.notify a) (q, s)).isSome = true) ↔
      wakeupGuard (q, s).1
    rw [Option.isSome_iff_exists]
    cases a with
    | waking =>
      exact (milestone1_waking_iff.1 (q, s) hreach')
    | needResched =>
      exact (milestone1_need_resched_iff.1 (q, s) hreach')
  · intro a
    cases a with
    | waking => exact ⟨rfl, rfl, rfl, rfl⟩
    | needResched => exact ⟨rfl, rfl, rfl, rfl⟩
