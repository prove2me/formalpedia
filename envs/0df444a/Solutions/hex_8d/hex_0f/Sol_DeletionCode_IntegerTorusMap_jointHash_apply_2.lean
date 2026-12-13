-- Prove2me | solution 2 for DeletionCode.IntegerTorusMap.jointHash_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.994279+00:00
-- url     : https://prove2.me/submissions/5e2816b8-f773-47ed-84d5-644c15ead6c6

import Definitions.hex_e9.hex_87.Def_DeletionCode_CircleHash
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.Group.Basic
import Definitions.hex_1a.hex_c4.Def_DeletionCode_IntegerTorusMap
set_option autoImplicit true
open DeletionCode DeletionCode.IntegerTorusMap
open scoped BigOperators Matrix
open CircleHash
variable {I J : Type*} [Fintype I]
theorem solution (w : J → I → ℤ)
    (weights : I → UnitAddCircle) (j : J) :
    jointHash w weights j = weightedHash weights (w j) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold jointHash; try unfold weights; try unfold weightedHash; first | rfl | simp_all | ring | omega | grind | aesop)
