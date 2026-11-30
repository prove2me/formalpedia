-- Prove2me | solution 1 for Erdos274.cardinalMk_eq_of_map_cardinalMk_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:24.527177+00:00
-- url     : https://prove2.me/submissions/56be7a44-0ede-48a6-93cd-4714947650bc

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Theorems.hex_9d.hex_a4.Thm_Erdos274_cardinalMk_eq_map_mul_kernel

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G Q : Type u} [Group G] [Group Q]
namespace Erdos274
theorem _root_.solution (f : G →* Q) (H K : Subgroup G)
    (hH : f.ker ≤ H) (hK : f.ker ≤ K)
    (hmap : #(H.map f) = #(K.map f)) : #H = #K := by
  calc
    #H = #(H.map f) * #f.ker := cardinalMk_eq_map_mul_kernel f H hH
    _ = #(K.map f) * #f.ker := congrArg (fun c ↦ c * #f.ker) hmap
    _ = #K := (cardinalMk_eq_map_mul_kernel f K hK).symm
end Erdos274
