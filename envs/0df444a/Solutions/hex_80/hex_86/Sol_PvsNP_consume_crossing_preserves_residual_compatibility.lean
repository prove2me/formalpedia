-- Prove2me | solution 1 for PvsNP.consume_crossing_preserves_residual_compatibility
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T04:29:42.821362+00:00
-- url     : https://prove2.me/submissions/a5fae0b9-0600-40be-9e03-9e9500fe9027

import Mathlib

set_option autoImplicit false

theorem solution
    {Control : Type*} (side : Bool) (control : Control)
    (active : Option (Bool × Control) × Option (Bool × Control))
    (rest destination : List (Option (Bool × Control) × Option (Bool × Control)))
    (alreadyArrived : active.1 = none) (departure : active.2 = some (side, control)) :
    let edge := fun (dir : Bool) (visits : List (Option (Bool × Control) × Option (Bool × Control))) =>
      visits.flatMap fun v =>
        (v.1.toList.filterMap fun incoming =>
          if incoming.1 = dir then some (!dir, incoming.2) else none) ++
          (v.2.toList.filter fun outgoing => outgoing.1 = dir)
    edge side (active :: rest) = edge (!side) destination →
    (∀ first later, destination = first :: later → ∃ q, first.1 = some (!side, q)) →
    ∃ first later, destination = first :: later ∧ first.1 = some (!side, control) ∧
      edge side rest = edge (!side) ((none, first.2) :: later) ∧
      edge (!side) rest = edge (!side) (active :: rest) ∧
      edge side ((none, first.2) :: later) = edge side destination ∧
      rest.length + ((none, first.2) :: later).length + 1 =
        (active :: rest).length + destination.length := by 
  intro edge matched approach
  have projected : edge (!side) destination = (side, control) :: edge side rest := by
    rw [← matched]
    cases side <;> simp [edge, alreadyArrived, departure]
  cases destination with
  | nil => simp [edge] at projected
  | cons first later =>
    obtain ⟨prior, arrives⟩ := approach first later rfl
    have same : prior = control := by
      cases side <;> simpa [edge, arrives] using congrArg List.head? projected
    subst prior
    refine ⟨first, later, rfl, arrives, ?_, ?_, ?_, ?_⟩
    · cases side <;> simpa [edge, arrives] using projected.symm
    · cases side <;> simp [edge, alreadyArrived, departure]
    · cases side <;> simp [edge, arrives]
    · simp
      omega

#print axioms solution
