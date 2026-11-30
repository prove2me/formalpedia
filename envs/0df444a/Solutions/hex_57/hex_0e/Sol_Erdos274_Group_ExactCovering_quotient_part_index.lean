-- Prove2me | solution 1 for Erdos274.Group.ExactCovering.quotient_part_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:58.482254+00:00
-- url     : https://prove2.me/submissions/eafac4a4-ca6d-4ed3-9e2c-228517e2289d

module
public import Definitions.hex_a4.hex_5b.Def_Erdos274_ExactCovering_FiniteIndex
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Theorems.hex_2a.hex_83.Thm_Erdos274_Group_ExactCovering_map_part_index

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
theorem _root_.solution (N : Subgroup G) [N.Normal]
    (hfull : ∀ j, N ≤ P.parts j) (i : ι) :
    ((P.quotient N hfull).parts i).index = (P.parts i).index := by
  exact P.map_part_index (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
    (fun j ↦ by rw [QuotientGroup.ker_mk']; exact hfull j) i
end Erdos274.Group.ExactCovering
