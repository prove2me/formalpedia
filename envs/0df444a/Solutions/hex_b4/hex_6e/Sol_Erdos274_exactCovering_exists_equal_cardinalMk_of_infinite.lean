-- Prove2me | solution 1 for Erdos274.exactCovering_exists_equal_cardinalMk_of_infinite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:31.427312+00:00
-- url     : https://prove2.me/submissions/f2ca398e-84ce-48f0-9337-5939b0a1fa29

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Theorems.hex_22.hex_7c.Thm_Erdos274_cardinalMk_subgroup_eq_of_finiteIndex
public import Theorems.hex_87.hex_68.Thm_Erdos274_Group_ExactCovering_part_finiteIndex


set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G]
variable {ι : Type v} [Fintype ι]
namespace Erdos274
theorem _root_.solution [Infinite G]
    (P : Group.ExactCovering G ι) (hι : 1 < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ #(P.parts i) = #(P.parts j) := by
  let : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp hι
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact ⟨i, j, hij,
    (cardinalMk_subgroup_eq_of_finiteIndex (P.parts i) (P.part_finiteIndex i)).trans
      (cardinalMk_subgroup_eq_of_finiteIndex (P.parts j) (P.part_finiteIndex j)).symm⟩
end Erdos274
