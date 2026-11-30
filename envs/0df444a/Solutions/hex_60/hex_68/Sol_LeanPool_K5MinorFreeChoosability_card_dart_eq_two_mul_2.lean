-- Prove2me | solution 2 for LeanPool.K5MinorFreeChoosability.card_dart_eq_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:13:20.353132+00:00
-- url     : https://prove2.me/submissions/0deda0ac-3605-4604-9600-cd97f41eacd4

module
public import Definitions.hex_d5.hex_17.Def_LeanPool_K5MinorFreeChoosability_Planar_Hypermap
public import Definitions.hex_76.hex_99.Def_LeanPool_K5MinorFreeChoosability_Planar_Embedding
public import Theorems.hex_61.hex_e7.Thm_LeanPool_K5MinorFreeChoosability_card_edgeSet_eq_cycleCount

set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} (G : SimpleGraph V)
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution [Finite V] : Nat.card G.Dart = 2 * cycleCount (dartSymm G) := by
  classical
  have := Fintype.ofFinite V
  rw [← card_edgeSet_eq_cycleCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    SimpleGraph.dart_card_eq_twice_card_edges, SimpleGraph.edgeFinset_card]
end LeanPool.K5MinorFreeChoosability
