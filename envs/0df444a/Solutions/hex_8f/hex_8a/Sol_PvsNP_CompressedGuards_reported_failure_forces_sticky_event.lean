-- Prove2me | solution 1 for PvsNP.CompressedGuards.reported_failure_forces_sticky_event
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T04:02:48.978303+00:00
-- url     : https://prove2.me/submissions/7e05a292-7310-4225-8222-853f59719b0d

import Mathlib

set_option autoImplicit false

theorem solution
    {C O : Type*} (step : C → C) (state : ℕ → C) (tick : ℕ → ℕ)
    (observe : C → ℕ → O) (predicted : ℕ → O) (guard : ℕ → O → Prop)
    (reportedEvent : C → Bool) (delay horizon reported : ℕ)
    (startTick : tick 0 = 0) (clockOrder : Monotone tick)
    (startObservation : observe (state 0) 0 = predicted 0)
    (passing : ∀ i, observe (state i) (tick i) = predicted i →
      guard i (observe (state i) (tick i)) →
      (step^[tick (i+1) - tick i]) (state i) = state (i+1) ∧
        observe (state (i+1)) (tick (i+1)) = predicted (i+1))
    (failing : ∀ i, ¬ guard i (observe (state i) (tick i)) →
      reportedEvent ((step^[delay]) (state i)) = true)
    (sticky : ∀ c, reportedEvent c = true → reportedEvent (step c) = true)
    (violation : ¬ guard reported (predicted reported))
    (within : tick reported + delay ≤ horizon) :
    reportedEvent ((step^[horizon]) (state 0)) = true := by
  classical
  let bad (i : ℕ) := ¬ guard i (predicted i)
  have existsBad : ∃ i, bad i := ⟨reported, violation⟩
  let first := Nat.find existsBad
  have firstBad : bad first := Nat.find_spec existsBad
  have firstLe : first ≤ reported := Nat.find_min' existsBad violation
  have earlier (i : ℕ) (before : i < first) : guard i (predicted i) := by
    by_contra failure
    exact (not_le_of_gt before) (Nat.find_min' existsBad failure)
  have authentic (i : ℕ) (before : i ≤ first) :
      (step^[tick i]) (state 0) = state i ∧ observe (state i) (tick i) = predicted i := by
    induction i with
    | zero => simpa [startTick] using startObservation
    | succ i ih =>
      have strictlyEarlier : i < first := by omega
      obtain ⟨atBoundary, agrees⟩ := ih strictlyEarlier.le
      have passes : guard i (observe (state i) (tick i)) := agrees.symm ▸ earlier i strictlyEarlier
      obtain ⟨moves, newObservation⟩ := passing i agrees passes
      have split : tick (i+1) = (tick (i+1) - tick i) + tick i := by
        exact (Nat.sub_add_cancel (clockOrder (Nat.le_add_right i 1))).symm
      refine ⟨?_, newObservation⟩
      calc
        (step^[tick (i+1)]) (state 0) =
            (step^[tick (i+1) - tick i]) ((step^[tick i]) (state 0)) := by
              rw [← Function.iterate_add_apply, ← split]
        _ = state (i+1) := by rw [atBoundary, moves]
  obtain ⟨atFirst, agrees⟩ := authentic first le_rfl
  have failureAtFirst : ¬ guard first (observe (state first) (tick first)) := by
    rw [agrees]
    exact firstBad
  have reached : reportedEvent ((step^[delay + tick first]) (state 0)) = true := by
    rw [Function.iterate_add_apply, atFirst]
    exact failing first failureAtFirst
  have fits : delay + tick first ≤ horizon := by
    have ordered := clockOrder firstLe
    omega
  have preserved (extra : ℕ) : reportedEvent ((step^[extra]) ((step^[delay + tick first]) (state 0))) = true := by
    induction extra with
    | zero => exact reached
    | succ extra ih => rw [Function.iterate_succ_apply']; exact sticky _ ih
  have splitHorizon : horizon = (horizon - (delay + tick first)) + (delay + tick first) := by omega
  calc
    reportedEvent ((step^[horizon]) (state 0)) =
        reportedEvent ((step^[horizon - (delay + tick first)]) ((step^[delay + tick first]) (state 0))) := by
          conv_lhs => rw [splitHorizon, Function.iterate_add_apply]
    _ = true := preserved _

#print axioms solution
