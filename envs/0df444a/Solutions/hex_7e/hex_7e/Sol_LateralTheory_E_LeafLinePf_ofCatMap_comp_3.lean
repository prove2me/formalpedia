-- Prove2me | solution 3 for LateralTheory.E.LeafLinePf.ofCatMap_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:24:32.648786+00:00
-- url     : https://prove2.me/submissions/0edfac10-dd08-40b9-9506-a2e5ca981ef7

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_3e.hex_6e.Def_Development_EtaleCohomology_EtaleSheaves_LeafLinePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafLinePf
theorem solution {C D F : CommRingCat.{0} ⥤ Cat.{0,0}} (α : C ⟶ D) (β : D ⟶ F) :
    ofCatMap α ≫ ofCatMap β = ofCatMap (α ≫ β) := by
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
  | (try unfold ofCatMap; first | rfl | ring | abel | norm_num | simp_all | grind)
