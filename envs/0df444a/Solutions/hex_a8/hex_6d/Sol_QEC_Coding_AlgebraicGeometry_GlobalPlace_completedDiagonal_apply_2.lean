-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.GlobalPlace.completedDiagonal_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.271562+00:00
-- url     : https://prove2.me/submissions/90ba88a4-e891-484b-977f-66de4fd10704

import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Algebra.Valued.ValuedField
import Definitions.hex_3d.hex_14.Def_QEC_Coding_AlgebraicGeometry_Adeles_Adele
import Definitions.hex_df.hex_ec.Def_QEC_Coding_AlgebraicGeometry_Adeles_CompletedGlobalAdele
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open Filter
open scoped RestrictedProduct WithZero
noncomputable section
open QEC.Coding.AlgebraicGeometry.GlobalPlace
variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
variable [IsScalarTower (Polynomial k) (RatFunc k) F]
variable [IsScalarTower k (RatFunc k) F]
variable [_root_.FunctionField k F]
variable [Algebra.IsSeparable (RatFunc k) F]
theorem solution (f : F) (P : GlobalPlace k F) :
    completedDiagonal (k := k) (F := F) f P = P.completionEmbedding f := by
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
  | (try unfold P.completionEmbedding; first | rfl | simp_all | ring | omega | grind | aesop)
