-- Prove2me | solution 1 for Erdos274.cardinalMk_eq_map_mul_kernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:06:19.644983+00:00
-- url     : https://prove2.me/submissions/90e95a22-cfdb-4d5f-8f1c-c7bc41c1a687

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G Q : Type u} [Group G] [Group Q]
namespace Erdos274
theorem _root_.solution (f : G →* Q) (H : Subgroup G)
    (hker : f.ker ≤ H) :
    #H = #(H.map f) * #f.ker := by
  let φ : H →* H.map f := f.subgroupMap H
  calc
    #H = #((H ⧸ φ.ker) × φ.ker) :=
      Subgroup.groupEquivQuotientProdSubgroup.cardinal_eq
    _ = #(H ⧸ φ.ker) * #φ.ker := by simp
    _ = #(H.map f) * #φ.ker := by
      rw [(QuotientGroup.quotientKerEquivOfSurjective φ
        (f.subgroupMap_surjective H)).cardinal_eq]
    _ = #(H.map f) * #(f.ker.subgroupOf H) := by
      rw [Subgroup.ker_subgroupMap]
    _ = #(H.map f) * #f.ker := by
      rw [(Subgroup.subgroupOfEquivOfLe hker).cardinal_eq]
end Erdos274
