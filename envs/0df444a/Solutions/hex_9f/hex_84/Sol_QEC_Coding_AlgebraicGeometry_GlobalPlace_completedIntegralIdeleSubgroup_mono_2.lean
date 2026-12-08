-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.GlobalPlace.completedIntegralIdeleSubgroup_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:10:31.067694+00:00
-- url     : https://prove2.me/submissions/bd9f5331-9ff1-46fd-8a7d-d315f31f809c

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
    {S T : Finset (GlobalPlace k F)} (hST : S ⊆ T) :
    completedIntegralIdeleSubgroup (k := k) (F := F) S ≤
      completedIntegralIdeleSubgroup (k := k) (F := F) T := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
