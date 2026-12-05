-- Prove2me | solution 1 for PvsNP.native_two_tape_disjoint_sweep
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T02:32:41.897624+00:00
-- url     : https://prove2.me/submissions/efb0de04-113b-4521-9f06-1afbfbcf99b9

import Mathlib
import Definitions.hex_0f.hex_28.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Basic

set_option autoImplicit false

namespace PvsNP.NativeDisjointSweep

open Turing.MultiTapeTM.Universal

def symbol (bit : Bool) : Option ℕ := if bit then some 1 else some 0

def advance : Act :=
  ⟨.zero, [(none, .pos), (none, .pos)], none, some 0⟩

/-- All legal pairs choose literally the same action. The absent row halts. -/
def desc : Desc :=
  ⟨2, 0, [
    (⟨0, none, [some 0, some 0]⟩, advance),
    (⟨0, none, [some 0, some 1]⟩, advance),
    (⟨0, none, [some 1, some 0]⟩, advance)]⟩

def entry (a b : List Bool) (u v : ℤ) (leftA leftB : List (Option ℕ)) : SCfg :=
  ⟨some 0, 0, [⟨u, leftA, a.map symbol⟩, ⟨v, leftB, b.map symbol⟩]⟩

def tick (c : SCfg) : SCfg := (stepWith desc c none).1

theorem step_pair (a b : Bool) (as bs : List Bool) (u v : ℤ)
    (leftA leftB : List (Option ℕ)) :
    tick (entry (a :: as) (b :: bs) u v leftA leftB) =
      if a && b then { entry (a :: as) (b :: bs) u v leftA leftB with state := none }
      else entry as bs (u + 1) (v + 1) (symbol a :: leftA) (symbol b :: leftB) := by
  cases a <;> cases b <;> rfl

theorem halted_fixed (c : SCfg) (halted : c.state = none) :
    ∀ n : ℕ, tick^[n] c = c := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [tick, stepWith, halted]

theorem advance_horizon_iff (a b : List Bool) (sameLength : a.length = b.length)
    (u v : ℤ) (leftA leftB : List (Option ℕ)) :
    (tick^[a.length] (entry a b u v leftA leftB)).state = some 0 ↔
      (true, true) ∉ a.zip b := by
  induction a generalizing b u v leftA leftB with
  | nil => simp [entry]
  | cons ha as ih =>
      cases b with
      | nil => simp at sameLength
      | cons hb bs =>
          have tailLength : as.length = bs.length := by simpa using sameLength
          simp only [List.length_cons, Function.iterate_succ_apply, step_pair, List.zip_cons_cons]
          cases ha <;> cases hb
          · simpa using ih bs tailLength (u + 1) (v + 1) (symbol false :: leftA) (symbol false :: leftB)
          · simpa using ih bs tailLength (u + 1) (v + 1) (symbol false :: leftA) (symbol true :: leftB)
          · simpa using ih bs tailLength (u + 1) (v + 1) (symbol true :: leftA) (symbol false :: leftB)
          · simp [halted_fixed, entry]

end PvsNP.NativeDisjointSweep

theorem solution (a b : List Bool) (sameLength : a.length = b.length)
    (u v : ℤ) (leftA leftB : List (Option ℕ)) :
    let symbol := fun bit : Bool => if bit then some (1 : ℕ) else some 0
    let action : Turing.MultiTapeTM.Universal.Act :=
      ⟨.zero, [(none, .pos), (none, .pos)], none, some 0⟩
    let scan : Turing.MultiTapeTM.Universal.Desc :=
      ⟨2, 0, [
        (⟨0, none, [some 0, some 0]⟩, action),
        (⟨0, none, [some 0, some 1]⟩, action),
        (⟨0, none, [some 1, some 0]⟩, action)]⟩
    let start : Turing.MultiTapeTM.Universal.SCfg :=
      ⟨some 0, 0, [⟨u, leftA, a.map symbol⟩, ⟨v, leftB, b.map symbol⟩]⟩
    let tick := fun c : Turing.MultiTapeTM.Universal.SCfg =>
      (Turing.MultiTapeTM.Universal.stepWith scan c none).1
    (tick^[a.length] start).state = some 0 ↔ (true, true) ∉ a.zip b := by
  exact PvsNP.NativeDisjointSweep.advance_horizon_iff a b sameLength u v leftA leftB
