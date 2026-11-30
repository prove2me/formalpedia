-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.quotient_mapped_leftCosets_pairwiseDisjoint_iff_part_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:13.593588+00:00
-- url     : https://prove2.me/submissions/411f1b88-36eb-478a-909a-f2f0a72fe6f0

module
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Theorems.hex_1c.hex_cc.Thm_Erdos274_Group_ExactCovering_map_leftCosets_pairwiseDisjoint_iff_ker_le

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
    (i : ι) [(P.parts i).Normal] :
    (Set.univ : Set ι).PairwiseDisjoint (fun j ↦
      (QuotientGroup.mk' (P.parts i)) (P.reps j) •
        ((P.parts j).map (QuotientGroup.mk' (P.parts i)) :
          Set (G ⧸ P.parts i))) ↔
      ∀ j, P.parts i ≤ P.parts j := by
  simpa only [QuotientGroup.ker_mk'] using
    P.map_leftCosets_pairwiseDisjoint_iff_ker_le
      (QuotientGroup.mk' (P.parts i))
end Erdos274.Group.ExactCovering
