-- Prove2me | solution 1 for Erdos274.subgroup_cardinalMk_eq_iff_index_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:21:01.354826+00:00
-- url     : https://prove2.me/submissions/3140b0b4-d5a8-4ffe-84b6-1f0f08d38b93

module
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Definitions.hex_c0.hex_56.Def_Erdos274_ExactCovering_Fibers
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Theorems.hex_f4.hex_b8.Thm_Erdos274_subgroup_natCard_eq_iff_index_eq
public import Theorems.hex_05.hex_0a.Thm_Erdos274_natCard_eq_iff_cardinalMk_eq


set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] [Finite G] {ι : Type v} [Fintype ι]
namespace Erdos274
theorem _root_.solution (H K : Subgroup G) :
    #H = #K ↔ H.index = K.index :=
  (natCard_eq_iff_cardinalMk_eq (α := H) (β := K)).symm.trans
    (subgroup_natCard_eq_iff_index_eq H K)
end Erdos274
