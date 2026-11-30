-- Prove2me | solution 1 for Montgomery.total_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:09:54.920955+00:00
-- url     : https://prove2.me/submissions/941d2ea5-486a-485f-a453-b25c29609c1a

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace Montgomery
theorem _root_.solution (T : Finset V) :
    total r G (Pi.single T 1) = if T ∈ G.cliqueFinset r then 1 else 0 := by
  unfold total
  by_cases hT : T ∈ G.cliqueFinset r
  · rw [sum_eq_single_of_mem T hT]
    · simp [hT]
    · intro K _ hK
      simp [Pi.single_apply, hK]
  · rw [sum_eq_zero]
    · simp [hT]
    · intro K hK
      have : K ≠ T := fun h => hT (h ▸ hK)
      simp [Pi.single_apply, this]
end Montgomery
