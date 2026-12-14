-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Out.UBC.toBase_eq_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:45:06.070637+00:00
-- url     : https://prove2.me/submissions/29f5e2ff-2884-41b3-a316-0dcb6e3f059f

import Mathlib
import Definitions.hex_18.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_UnifBaseChangeInjOfSeamsCS
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_e7.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullbackDegree_EpsPullbackFst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.UBC
open Semi
theorem solution {S S' : Scheme.{0}} (f : S' ⟶ S) (A : Over S) (T : Over S')
    (x : T ⟶ (Over.pullback f).obj A) :
    toBase (pullback.condition : pullback.fst A.hom f ≫ A.hom = pullback.snd A.hom f ≫ f) x =
      ((Over.mapPullbackAdj f).homEquiv T A).symm x := by
  try intros
  first | rfl | ring | abel | omega | norm_num | simp | simp_all | (ext; simp)
