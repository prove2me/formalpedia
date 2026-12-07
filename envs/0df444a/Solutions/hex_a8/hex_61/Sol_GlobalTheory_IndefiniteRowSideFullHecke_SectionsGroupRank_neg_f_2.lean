-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.SectionsGroupRank.neg_f
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:09.378603+00:00
-- url     : https://prove2.me/submissions/bb31634d-d51c-4836-b76f-d2e23a0059bf

import Mathlib
import Definitions.hex_43.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaPt
import Definitions.hex_2b.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_SectionsGroupRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SectionsGroupRank
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable {A} {L : LB A.left} {a : ℤ} {T : Over S}
theorem solution (s : Secs A L a T) (j) : LB.Sec.f (-s) j = - LB.Sec.f s j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
