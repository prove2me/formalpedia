-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Parts.single_tail_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:53:15.794708+00:00
-- url     : https://prove2.me/submissions/c0d09479-a7d4-4684-98bd-d734da94d537

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

set_option autoImplicit false

theorem solution :
    -- vertices a = 0, b = 1, c = 2; w u v = weight of the arc u → v; threshold τ = 5
    let w : Fin 3 → Fin 3 → ℕ := ![![0, 6, 6], ![6, 0, 0], ![3, 3, 0]]
    let τ : ℕ := 5
    -- quotient edge A → C: one original vertex u ∈ A sends more than τ into C
    let edge : Finset (Fin 3) → Finset (Fin 3) → Prop := fun A C =>
      ∃ u ∈ A, τ < C.sum fun v => w u v
    -- singleton stage: a ⇄ b and a → c are quotient edges, but c sends no quotient edge
    (edge {0} {1} ∧ edge {1} {0} ∧ edge {0} {2} ∧ ¬ edge {2} {0} ∧ ¬ edge {2} {1}) ∧
    -- each arc out of c is individually light
    (∀ v : Fin 3, w 2 v ≤ τ) ∧
    -- after a and b merge, the six units sent by c give the reverse quotient edge
    edge {2} {0, 1} ∧
    -- in that further round {a, b} → {c} is also a quotient edge, so the two parts form one SCC
    edge {0, 1} {2} := by
  intro w τ edge
  simp only [edge, w, τ]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> decide
