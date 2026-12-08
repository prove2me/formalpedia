-- Prove2me | solution 3 for Erdos274.HallRestriction.fiberPart_index
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:23:05.513959+00:00
-- url     : https://prove2.me/submissions/39e7071e-fcf7-481b-9814-b80a3acb08b4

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold index; try unfold P.parts; try unfold relIndex; first | rfl | ring | abel | norm_num | simp_all | grind)
