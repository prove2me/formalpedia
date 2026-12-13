-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.GlobalPlace.completedAdeleUnitsEquivIdele_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.675368+00:00
-- url     : https://prove2.me/submissions/2cfd7ac5-7b3c-422a-8ed0-51760848c778

import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Definitions.hex_df.hex_ec.Def_QEC_Coding_AlgebraicGeometry_Adeles_CompletedGlobalAdele
import Definitions.hex_4f.hex_9f.Def_QEC_Coding_AlgebraicGeometry_Adeles_CompletedGlobalIdele
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open Filter
open scoped RestrictedProduct WithZero
noncomputable section
open QEC.Coding.AlgebraicGeometry.GlobalPlace
variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
theorem solution
    (x : (CompletedGlobalAdele (k := k) (F := F))ˣ)
    (P : GlobalPlace k F) :
    completedAdeleUnitsEquivIdele (k := k) (F := F) x P = x.1 P := by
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
