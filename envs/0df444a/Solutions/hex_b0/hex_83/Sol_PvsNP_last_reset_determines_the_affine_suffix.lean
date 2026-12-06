-- Prove2me | solution 1 for PvsNP.last_reset_determines_the_affine_suffix
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:39:05.990848+00:00
-- url     : https://prove2.me/submissions/d19f5ef6-9646-483b-baa9-df4b36ff6800

import Mathlib

set_option autoImplicit false

namespace PvsNP.WidthTwoLastReset

/-- A transition on two states is a permutation (XOR by a fixed bit)
or a reset to a fixed bit. -/
theorem two_state_step (f : Bool → Bool) (b : Bool) :
    f b = if f false = f true then f false else xor b (f false) := by
  cases hf : f false <;> cases ht : f true <;> cases b <;> simp [hf, ht]

variable {R : Type*} [AddCommMonoid R]

def apply (state : R) (instruction : Bool × R) : R :=
  if instruction.1 then state + instruction.2 else instruction.2

theorem no_reset (instructions : List (Bool × R)) (start : R)
    (live : ∀ item ∈ instructions, item.1 = true) :
    instructions.foldl apply start = start + (instructions.map Prod.snd).sum := by
  induction instructions generalizing start with
  | nil => simp
  | cons item rest ih =>
    have selected : item.1 = true := live item (by simp)
    have remaining : ∀ other ∈ rest, other.1 = true :=
      fun other h => live other (List.mem_cons_of_mem _ h)
    simp only [List.foldl_cons, apply, selected, if_true, ih _ remaining, List.map_cons,
      List.sum_cons, add_assoc]

theorem last_reset (before after : List (Bool × R)) (start base : R)
    (live : ∀ item ∈ after, item.1 = true) :
    (before ++ (false, base) :: after).foldl apply start =
      base + (after.map Prod.snd).sum := by
  rw [List.foldl_append, List.foldl_cons]
  simp only [apply, Bool.false_eq_true, if_false]
  exact no_reset after base live

omit [AddCommMonoid R] in
theorem split_at_last_reset (instructions : List (Bool × R)) :
    (∀ item ∈ instructions, item.1 = true) ∨
      ∃ before after : List (Bool × R), ∃ base : R,
        instructions = before ++ (false, base) :: after ∧
          ∀ item ∈ after, item.1 = true := by
  induction instructions using List.reverseRecOn with
  | nil => exact Or.inl (fun _ h => by simp at h)
  | @append_singleton pre tail ih =>
    cases keep : tail.1 with
    | false =>
      right
      have entry : tail = (false, tail.2) := Prod.ext keep rfl
      exact ⟨pre, [], tail.2, congrArg (fun a => pre ++ [a]) entry, fun _ h => by simp at h⟩
    | true =>
      rcases ih with all | ⟨left, right, base, ordered, rest⟩
      · left
        intro item atItem
        rcases List.mem_append.mp atItem with h | h
        · exact all item h
        · obtain rfl := List.mem_singleton.mp h
          exact keep
      · right
        refine ⟨left, right ++ [tail], base, by rw [ordered, List.append_assoc, List.cons_append], ?_⟩
        intro item atItem
        rcases List.mem_append.mp atItem with h | h
        · exact rest item h
        · obtain rfl := List.mem_singleton.mp h
          exact keep

end PvsNP.WidthTwoLastReset

theorem solution {R : Type} [AddCommMonoid R] (instructions : List (Bool × R)) (start : R) :
    let step := fun (state : R) (instruction : Bool × R) =>
      if instruction.1 then state + instruction.2 else instruction.2
    ((∀ item ∈ instructions, item.1 = true) ∧
      instructions.foldl step start = start + (instructions.map Prod.snd).sum) ∨
    (∃ before after : List (Bool × R), ∃ base : R,
      instructions = before ++ (false, base) :: after ∧
        (∀ item ∈ after, item.1 = true) ∧
        instructions.foldl step start = base + (after.map Prod.snd).sum) := by
  rcases PvsNP.WidthTwoLastReset.split_at_last_reset instructions with live | ⟨pre, tail, b, eq, live⟩
  · exact Or.inl ⟨live, PvsNP.WidthTwoLastReset.no_reset instructions start live⟩
  · refine Or.inr ⟨pre, tail, b, eq, live, ?_⟩
    rw [eq]
    exact PvsNP.WidthTwoLastReset.last_reset pre tail start b live
