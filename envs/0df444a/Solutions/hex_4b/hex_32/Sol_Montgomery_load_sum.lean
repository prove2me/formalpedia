-- Prove2me | solution 1 for Montgomery.load_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:39:13.084797+00:00
-- url     : https://prove2.me/submissions/121eb8ea-4404-45bc-bc98-1d2b0df1f28d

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
theorem _root_.solution {ι : Type*} (s : Finset ι) (ψ : ι → Finset V → ℝ) (p q : V) :
    load r G (∑ i ∈ s, ψ i) p q = ∑ i ∈ s, load r G (ψ i) p q := by
  simp only [load, Finset.sum_apply]
  exact sum_comm
end Montgomery
