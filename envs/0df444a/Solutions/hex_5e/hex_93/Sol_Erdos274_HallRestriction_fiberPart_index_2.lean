-- Prove2me | solution 2 for Erdos274.HallRestriction.fiberPart_index
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:32:05.691852+00:00
-- url     : https://prove2.me/submissions/7b4d2d39-e3af-4fe1-a514-5c97bf058bd2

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
theorem solution (P : Group.ExactCovering G ι) (K : Subgroup G) {x : G}
    (i : P.FiberIndex K x) :
    (P.fiberPart (x := x) K i).index = (P.parts i.1).relIndex K := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
