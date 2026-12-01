-- Prove2me | solution 1 for Furedi.two_mul_ncard_edgeSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:23:22.566259+00:00
-- url     : https://prove2.me/submissions/61ea77be-5dfc-4160-b7b7-b27eecb14863

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]
namespace Furedi
theorem _root_.solution {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    2 * H.edgeSet.ncard = ∑ u, ∑ v, if H.Adj u v then 1 else 0 := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun u _ => ?_
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
end Furedi
