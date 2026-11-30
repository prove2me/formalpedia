-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.finiteQuotientCover_part_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:10.597858+00:00
-- url     : https://prove2.me/submissions/2502b3f3-5a8d-4dd3-a124-5d9c0ddac21e

module
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Theorems.hex_57.hex_0e.Thm_Erdos274_Group_ExactCovering_quotient_part_index
public import Theorems.hex_f5.hex_ab.Thm_Erdos274_Group_ExactCovering_commonCore_le_part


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
theorem _root_.solution (i : ι) :
    (P.finiteQuotientCover.parts i).index = (P.parts i).index := by
  exact P.quotient_part_index P.commonCore P.commonCore_le_part i
end Erdos274.Group.ExactCovering
