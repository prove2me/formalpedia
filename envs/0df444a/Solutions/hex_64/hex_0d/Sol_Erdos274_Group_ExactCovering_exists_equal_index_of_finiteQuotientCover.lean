-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.exists_equal_index_of_finiteQuotientCover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:39.692382+00:00
-- url     : https://prove2.me/submissions/2f044e76-eade-4c4a-8c79-a0fc6672d41e

module
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Theorems.hex_64.hex_10.Thm_Erdos274_Group_ExactCovering_finiteQuotientCover_part_index

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped Cardinal Pointwise
open Erdos274
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open Erdos274.Group Erdos274.Group.ExactCovering
variable (P : Group.ExactCovering G ι)
variable (P : Group.ExactCovering G ι)
namespace Erdos274.Group.ExactCovering
theorem _root_.solution
    (h : ∃ i j, i ≠ j ∧ (P.finiteQuotientCover.parts i).index =
      (P.finiteQuotientCover.parts j).index) :
    ∃ i j, i ≠ j ∧ (P.parts i).index = (P.parts j).index := by
  obtain ⟨i, j, hij, hind⟩ := h
  exact ⟨i, j, hij, by
    rwa [P.finiteQuotientCover_part_index i, P.finiteQuotientCover_part_index j] at hind⟩
end Erdos274.Group.ExactCovering
