-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.quotient_mapped_leftCosets_pairwiseDisjoint_iff_part_eq_commonCore
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:21.097045+00:00
-- url     : https://prove2.me/submissions/599b68e4-2a6c-4c22-b8b1-f1ded34547aa

module
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Theorems.hex_68.hex_e3.Thm_Erdos274_Group_ExactCovering_quotient_mapped_leftCosets_pairwiseDisjoint_iff_part_le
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
theorem _root_.solution
    (i : ι) [(P.parts i).Normal] :
    (Set.univ : Set ι).PairwiseDisjoint (fun j ↦
      (QuotientGroup.mk' (P.parts i)) (P.reps j) •
        ((P.parts j).map (QuotientGroup.mk' (P.parts i)) :
          Set (G ⧸ P.parts i))) ↔
      P.parts i = P.commonCore := by
  rw [P.quotient_mapped_leftCosets_pairwiseDisjoint_iff_part_le i]
  constructor
  · intro hle
    apply le_antisymm
    · apply Subgroup.normal_le_normalCore.mpr
      exact le_iInf hle
    · exact P.commonCore_le_part i
  · intro hi j
    rw [hi]
    exact P.commonCore_le_part j
end Erdos274.Group.ExactCovering
