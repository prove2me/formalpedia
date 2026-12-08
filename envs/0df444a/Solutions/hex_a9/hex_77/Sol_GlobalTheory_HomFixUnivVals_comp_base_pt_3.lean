-- Prove2me | solution 3 for GlobalTheory.HomFixUnivVals.comp_base_pt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:38:05.207057+00:00
-- url     : https://prove2.me/submissions/2cfe35d4-cf8b-4d50-be0d-91fdb854c1e8

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_9e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZeroSectionValueInPowerFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
open GlobalTheory GlobalTheory.HomFixUnivVals
open TopologicalSpace Opposite
theorem solution {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g).base x = g.base (f.base x) := by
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
  | (try unfold base; try unfold g.base; try unfold f.base; first | rfl | ring | abel | norm_num | simp_all | grind)
