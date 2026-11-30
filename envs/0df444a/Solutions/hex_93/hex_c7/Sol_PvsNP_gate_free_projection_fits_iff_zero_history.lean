-- Prove2me | solution 1 for PvsNP.gate_free_projection_fits_iff_zero_history
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T00:53:42.842826+00:00
-- url     : https://prove2.me/submissions/9b53d81d-efc0-47d2-ae9b-ae437a5864a5

import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace PvsNP

inductive GateFreeOutput (Position : Type) where
  | constant (bit : Bool)
  | wire (position : Position)
  | negatedWire (position : Position)

def GateFreeOutput.eval {Position : Type} (output : GateFreeOutput Position)
    (a : Position → Bool) : Bool :=
  match output with
  | .constant b => b
  | .wire i => a i
  | .negatedWire i => !(a i)

/-- A one-hot pending sample forces the positive pivot wire after two
known-zero sample labels whose addresses have disjoint one supports. -/
theorem gate_free_fits_history_iff_all_zero {Position : Type}
    (earlier : ℕ → Prop) (sample : ℕ → Position → Bool)
    (pending : Position → Bool) (pivot : Position) (label : ℕ → Bool)
    (oneHot : pending pivot = true) (noOther : ∀ i, pending i = true → i = pivot)
    (pivotWasZero : ∀ j, earlier j → sample j pivot = false)
    (quiet1 quiet2 : ℕ) (seen1 : earlier quiet1) (seen2 : earlier quiet2)
    (zero1 : label quiet1 = false) (zero2 : label quiet2 = false)
    (disjoint : ∀ i, sample quiet1 i = false ∨ sample quiet2 i = false) :
    (∃ output : GateFreeOutput Position, output.eval pending = true ∧
      ∀ j, earlier j → output.eval (sample j) = label j) ↔
      ∀ j, earlier j → label j = false := by
  constructor
  · rintro ⟨output, matchesPending, matchesHistory⟩
    cases output with
    | constant bit =>
        have val : bit = true := matchesPending
        have quiet : bit = false := (matchesHistory quiet1 seen1).trans zero1
        rw [val] at quiet
        contradiction
    | wire i =>
        have equal := noOther i matchesPending
        subst i
        intro j seen
        exact (matchesHistory j seen).symm.trans (pivotWasZero j seen)
    | negatedWire i =>
        have check1 : Bool.not (sample quiet1 i) = false := (matchesHistory quiet1 seen1).trans zero1
        have check2 : Bool.not (sample quiet2 i) = false := (matchesHistory quiet2 seen2).trans zero2
        rcases disjoint i with one | two
        · simp [one] at check1
        · simp [two] at check2
  · intro all
    exact ⟨.wire pivot, oneHot, fun j seen => (pivotWasZero j seen).trans (all j seen).symm⟩

end PvsNP

theorem solution {Position : Type}
    (earlier : ℕ → Prop) (sample : ℕ → Position → Bool)
    (pending : Position → Bool) (pivot : Position) (label : ℕ → Bool)
    (oneHot : pending pivot = true) (noOther : ∀ i, pending i = true → i = pivot)
    (pivotWasZero : ∀ j, earlier j → sample j pivot = false)
    (quiet1 quiet2 : ℕ) (seen1 : earlier quiet1) (seen2 : earlier quiet2)
    (zero1 : label quiet1 = false) (zero2 : label quiet2 = false)
    (disjoint : ∀ i, sample quiet1 i = false ∨ sample quiet2 i = false) :
    let fits := fun output : (Position → Bool) → Bool =>
      output pending = true ∧ ∀ j, earlier j → output (sample j) = label j
    ((∃ bit : Bool, fits (fun _ => bit)) ∨
      (∃ i : Position, fits (fun input => input i)) ∨
      (∃ i : Position, fits (fun input => Bool.not (input i)))) ↔
      ∀ j, earlier j → label j = false := by
  have characterized :=
    PvsNP.gate_free_fits_history_iff_all_zero earlier sample pending pivot label oneHot noOther
      pivotWasZero quiet1 quiet2 seen1 seen2 zero1 zero2 disjoint
  dsimp only
  constructor
  · rintro (⟨bit, h⟩ | ⟨i, h⟩ | ⟨i, h⟩)
    · exact characterized.mp ⟨.constant bit, h⟩
    · exact characterized.mp ⟨.wire i, h⟩
    · exact characterized.mp ⟨.negatedWire i, h⟩
  · intro h
    exact Or.inr (Or.inl ⟨pivot, oneHot, fun j seen => (pivotWasZero j seen).trans (h j seen).symm⟩)
