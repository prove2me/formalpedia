-- Prove2me | solution 3 for GlobalTheory.WeilPullNoncomm.heisEquiv_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:11:34.955685+00:00
-- url     : https://prove2.me/submissions/de9acc12-bcbf-4ae4-b027-c516b521840f

import Mathlib
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NotWeilIsGrpPullback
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilPullNoncomm
open GlobalTheory.CommPairing
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
theorem solution {S : Scheme.{0}} {T T' : Over S} (g : T' ⟶ T) (x : T ⟶ heisObj S) :
    heisEquiv T' (g ≫ x) = Heis.map g.left.appTop.hom (heisEquiv T x) := by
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
  | (try unfold Heis.map; try unfold g.left.appTop.hom; first | rfl | ring | abel | norm_num | simp_all | grind)
