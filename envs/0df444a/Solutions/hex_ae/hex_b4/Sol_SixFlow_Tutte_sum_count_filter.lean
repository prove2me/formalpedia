-- Prove2me | solution 1 for SixFlow.Tutte.sum_count_filter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:54:04.50755+00:00
-- url     : https://prove2.me/submissions/82ef9fb5-6bf9-4aa9-a9d9-f14d505188e5

module
public import Mathlib
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.Tutte
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace SixFlow.Tutte
theorem _root_.solution {α : Type*} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (l : List α) :
    ∑ a ∈ univ.filter P, (l.count a : ℤ) = (l.countP (fun a => decide (P a)) : ℤ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.count_cons, List.countP_cons, Nat.cast_add, sum_add_distrib, ih]
    congr 1
    by_cases hx : P x
    · rw [sum_eq_single_of_mem x (by simp [hx])]
      · simp [hx]
      · intro b _ hb
        simp [Ne.symm hb, beq_iff_eq]
    · rw [sum_eq_zero]
      · simp [hx]
      · intro b hb
        have : x ≠ b := fun h => hx (h ▸ (mem_filter.mp hb).2)
        simp [beq_iff_eq, this]
end SixFlow.Tutte
