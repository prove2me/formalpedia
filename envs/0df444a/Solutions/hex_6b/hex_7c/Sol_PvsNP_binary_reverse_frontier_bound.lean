-- Prove2me | solution 1 for PvsNP.binary_reverse_frontier_bound
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T01:11:11.353819+00:00
-- url     : https://prove2.me/submissions/13ea4f8e-0294-4487-9178-3daa742fe65e

import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace PvsNP

/-- Replacing one gate on the reverse exploration frontier by its two
operands adds at most one vertex. -/
theorem binary_expansion_frontier_card_le {Vertex : Type} [DecidableEq Vertex]
    (frontier : Finset Vertex) (gate left right : Vertex) (present : gate ∈ frontier) :
    (insert left (insert right (frontier.erase gate))).card ≤ frontier.card + 1 := by
  have outer := Finset.card_insert_le left (insert right (frontier.erase gate))
  have inner := Finset.card_insert_le right (frontier.erase gate)
  have erased := Finset.card_erase_add_one present
  omega

end PvsNP

theorem solution {Vertex Input : Type} [DecidableEq Vertex]
    (frontier : ℕ → Finset Vertex) (out : Vertex) (steps : ℕ)
    (gate left right : ℕ → Vertex) (op : ℕ → Bool → Bool → Bool)
    (eval : Input → Vertex → Bool)
    (initial : frontier 0 = {out})
    (update : ∀ i < steps, frontier (i + 1) =
      if gate i ∈ frontier i then insert (left i) (insert (right i) ((frontier i).erase (gate i)))
      else frontier i)
    (computes : ∀ i < steps, ∀ x,
      eval x (gate i) = op i (eval x (left i)) (eval x (right i))) :
    (frontier steps).card ≤ steps + 1 ∧
      ∀ x y, (∀ v ∈ frontier steps, eval x v = eval y v) → eval x out = eval y out := by
  have result (depth : ℕ) (within : depth ≤ steps) :
      (frontier depth).card ≤ depth + 1 ∧
        ∀ x y, (∀ v ∈ frontier depth, eval x v = eval y v) → eval x out = eval y out := by
    induction depth with
    | zero =>
        rw [initial]
        exact ⟨by simp, fun x y agree => agree out (by simp)⟩
    | succ depth ih =>
        have earlier : depth < steps := by omega
        obtain ⟨card, relevant⟩ := ih (by omega)
        rw [update depth earlier]
        by_cases selected : gate depth ∈ frontier depth
        · rw [if_pos selected]
          have count := PvsNP.binary_expansion_frontier_card_le (frontier depth) (gate depth)
            (left depth) (right depth) selected
          refine ⟨by omega, ?_⟩
          intro x y agrees
          apply relevant x y
          intro v membership
          by_cases isGate : v = gate depth
          · subst v
            have leftEq := agrees (left depth) (by simp)
            have rightEq := agrees (right depth) (by simp)
            rw [computes depth earlier x, computes depth earlier y, leftEq, rightEq]
          · apply agrees v
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨isGate, membership⟩))
        · rw [if_neg selected]
          exact ⟨by omega, relevant⟩
  exact result steps (Nat.le_refl steps)
