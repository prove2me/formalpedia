-- Prove2me | solution 1 for Erdos274.finiteQuotientCover_cardinalMk_eq_imp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:12.276435+00:00
-- url     : https://prove2.me/submissions/a922e2cd-d08e-47c0-9c1e-858a111ca0c4

module
public import Definitions.hex_e7.hex_5e.Def_Erdos274_ExactCovering_Quotient
public import Definitions.hex_1a.hex_08.Def_Erdos274_ExactCovering_Cardinality
public import Theorems.hex_01.hex_3e.Thm_Erdos274_finiteQuotientCover_part_cardinalMk

set_option autoImplicit true
@[expose] public section
public section
universe u v
open scoped BigOperators Cardinal Pointwise
open Erdos274
variable {G Q : Type u} [Group G] [Group Q]
variable {ι : Type v} [Fintype ι]
namespace Erdos274
theorem _root_.solution
    (P : Group.ExactCovering G ι) (i j : ι)
    (h : #(P.finiteQuotientCover.parts i) = #(P.finiteQuotientCover.parts j)) :
    #(P.parts i) = #(P.parts j) := by
  calc
    #(P.parts i) = #(P.finiteQuotientCover.parts i) * #P.commonCore :=
      finiteQuotientCover_part_cardinalMk P i
    _ = #(P.finiteQuotientCover.parts j) * #P.commonCore :=
      congrArg (fun c ↦ c * #P.commonCore) h
    _ = #(P.parts j) := (finiteQuotientCover_part_cardinalMk P j).symm
end Erdos274
