-- Prove2me | solution 1 for Montgomery.total_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:44:46.071013+00:00
-- url     : https://prove2.me/submissions/c53bcea5-8fc4-4aef-9506-e642d0decb2b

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
theorem _root_.solution {ι : Type*} (s : Finset ι) (ψ : ι → Finset V → ℝ) :
    total r G (∑ i ∈ s, ψ i) = ∑ i ∈ s, total r G (ψ i) := by
  simp only [total, Finset.sum_apply]
  exact sum_comm
end Montgomery
