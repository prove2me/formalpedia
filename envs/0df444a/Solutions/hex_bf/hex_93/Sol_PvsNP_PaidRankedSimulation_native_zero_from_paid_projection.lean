-- Prove2me | solution 1 for PvsNP.PaidRankedSimulation.native_zero_from_paid_projection
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T06:23:41.396017+00:00
-- url     : https://prove2.me/submissions/58206ae9-9417-4884-a808-d7ae69d439de

import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic
import Mathlib

set_option autoImplicit false

open Turing.MultiTapeTM.Universal

namespace PvsNP.NativeRankedWatchTape

open Turing.MultiTapeTM.Universal

def run (d : Desc) (x : List ℕ) (t : ℕ) : SCfg × List ℕ :=
  (stepOut d x)^[t] (init d, [])

theorem run_succ (d : Desc) (x : List ℕ) (t : ℕ) :
    run d x (t+1) = stepOut d x (run d x t) := by
  unfold run
  exact Function.iterate_succ_apply' _ _ _

theorem mem_run_output_at (d : Desc) (x : List ℕ) (T v : ℕ) :
    v ∈ (run d x T).2 ↔ ∃ t < T, (step d x (run d x t).1).2 = some v := by
  induction T with
  | zero => simp [run]
  | succ T previous =>
    rw [run_succ, stepOut, List.mem_append, previous]
    have last : v ∈ (step d x (run d x T).1).2.toList ↔
        (step d x (run d x T).1).2 = some v := by
      cases output : (step d x (run d x T).1).2 <;> simp [eq_comm]
    rw [last]
    constructor
    · rintro (⟨t, inside, emits⟩ | lastTick)
      · exact ⟨t, by omega, emits⟩
      · exact ⟨T, by omega, lastTick⟩
    · rintro ⟨t, before, tick⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp before with earlier | same
      · exact Or.inl ⟨t, earlier, tick⟩
      · exact Or.inr (same ▸ tick)

end PvsNP.NativeRankedWatchTape

namespace PvsNP.PaidRankedSimulation

def spent {S : Type*} (next : S → S) (charge : S → ℕ) (start : S) : ℕ → ℕ
  | 0 => 0
  | t+1 => charge start + spent next charge (next start) t

/-- A strictly decreasing positive rank counts all proof steps. A separate
budget pays only for native steps. An emitting step needs one more tick. -/
theorem reaches_by_paid_rank {S : Type*} (next : S → S) (charge : S → ℕ)
    (event invariant : S → Prop) (rank budget : S → ℕ)
    (progress : ∀ s, invariant s → (event s ∧ 0 < budget s) ∨
      (invariant (next s) ∧ rank (next s) < rank s ∧ charge s + budget (next s) ≤ budget s))
    (start : S) (initial : invariant start) :
    ∃ t, event ((next^[t]) start) ∧ spent next charge start t < budget start := by
  have go (bound : ℕ) : ∀ s, rank s ≤ bound → invariant s →
      ∃ t, event ((next^[t]) s) ∧ spent next charge s t < budget s := by
    induction bound using Nat.strong_induction_on with
    | h bound smaller =>
      intro s fits good
      rcases progress s good with ⟨emits, canPay⟩ | ⟨continues, decreases, paid⟩
      · exact ⟨0, emits, canPay⟩
      · obtain ⟨t, emits, clock⟩ := smaller (rank (next s)) (decreases.trans_le fits) (next s) le_rfl continues
        refine ⟨t+1, ?_, by simp only [spent]; omega⟩
        rw [Function.iterate_succ_apply]
        exact emits
  exact go (rank start) start le_rfl initial

theorem projection_after_spent {S C : Type*} (next : S → S) (tick : C → C)
    (charge : S → ℕ) (project : S → C)
    (projects : ∀ s, project (next s) = (tick^[charge s]) (project s))
    (start : S) (t : ℕ) :
    project ((next^[t]) start) = (tick^[spent next charge start t]) (project start) := by
  induction t generalizing start with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih, projects, spent]
    rw [Nat.add_comm (charge start), Function.iterate_add_apply]

open Turing.MultiTapeTM.Universal
open PvsNP.NativeRankedWatchTape (run run_succ mem_run_output_at)

/-- Proof steps can stutter at the same concrete native configuration
without being charged against the native deadline. -/
theorem native_zero_of_paid_projection (d : Desc) (x : List ℕ) (T : ℕ)
    {S : Type*} (next : S → S) (charge : S → ℕ) (project : S → SCfg)
    (projects : ∀ s, project (next s) =
      ((fun c => (step d x c).1)^[charge s]) (project s))
    (invariant : S → Prop) (rank budget : S → ℕ)
    (progress : ∀ s, invariant s →
      ((step d x (project s)).2 = some 0 ∧ 0 < budget s) ∨
      (invariant (next s) ∧ rank (next s) < rank s ∧ charge s + budget (next s) ≤ budget s))
    (start : S) (initial : invariant start) (startConfig : project start = init d)
    (nativeBudget : budget start ≤ T) :
    0 ∈ (simulate d x T).1 := by
  let tick := fun c : SCfg => (step d x c).1
  have runConfig (t : ℕ) : (tick^[t]) (init d) = (run d x t).1 := by
    induction t with
    | zero => rfl
    | succ t previous =>
      rw [Function.iterate_succ_apply', previous, run_succ]
      rfl
  obtain ⟨t, emits, clock⟩ := reaches_by_paid_rank next charge
    (fun s => (step d x (project s)).2 = some 0) invariant rank budget progress start initial
  change (step d x (project ((next^[t]) start))).2 = some 0 at emits
  rw [projection_after_spent next tick charge project projects, startConfig, runConfig] at emits
  exact (mem_run_output_at d x T 0).mpr ⟨_, clock.trans_le nativeBudget, emits⟩

end PvsNP.PaidRankedSimulation


theorem solution (d : Desc) (x : List ℕ) (T : ℕ)
    {S : Type*} (next : S → S) (charge : S → ℕ) (project : S → SCfg)
    (projects : ∀ s, project (next s) =
      ((fun c => (step d x c).1)^[charge s]) (project s))
    (invariant : S → Prop) (rank budget : S → ℕ)
    (progress : ∀ s, invariant s →
      ((step d x (project s)).2 = some 0 ∧ 0 < budget s) ∨
      (invariant (next s) ∧ rank (next s) < rank s ∧ charge s + budget (next s) ≤ budget s))
    (start : S) (initial : invariant start) (startConfig : project start = init d)
    (nativeBudget : budget start ≤ T) :
    0 ∈ (simulate d x T).1 := by
  exact PvsNP.PaidRankedSimulation.native_zero_of_paid_projection d x T next charge project projects
    invariant rank budget progress start initial startConfig nativeBudget

#print axioms solution
