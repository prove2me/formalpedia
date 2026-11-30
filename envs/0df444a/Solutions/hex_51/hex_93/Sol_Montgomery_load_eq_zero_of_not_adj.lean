-- Prove2me | solution 1 for Montgomery.load_eq_zero_of_not_adj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:24:23.356167+00:00
-- url     : https://prove2.me/submissions/0c6f45af-c6b9-4833-bec0-e94e8344764d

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
theorem _root_.solution (ψ : Finset V → ℝ) {p q : V} (hne : p ≠ q) (h : ¬ G.Adj p q) :
    load r G ψ p q = 0 := by
  unfold load
  rw [sum_eq_zero]
  intro K hK
  rw [mem_filter] at hK
  exact absurd ((SimpleGraph.mem_cliqueFinset_iff.1 hK.1).1 hK.2.1 hK.2.2 hne) h
end Montgomery
