-- Prove2me | solution 1 for Erdos274.HallRestriction.fiberPart_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:18.444639+00:00
-- url     : https://prove2.me/submissions/cc257492-ffba-4635-b03f-373537e49411

module
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction

set_option autoImplicit true
@[expose] public section
public section
universe u v
open Erdos274
open Erdos274.HallRestriction
open MulAction Finset
open scoped Pointwise
variable {G : Type u} [Group G]
variable {ι : Type v} [Fintype ι]
namespace Erdos274.HallRestriction
theorem _root_.solution (P : Group.ExactCovering G ι) (K : Subgroup G) {x : G}
    (i : P.FiberIndex K x) :
    (P.fiberPart (x := x) K i).index = (P.parts i.1).relIndex K := rfl
end Erdos274.HallRestriction
