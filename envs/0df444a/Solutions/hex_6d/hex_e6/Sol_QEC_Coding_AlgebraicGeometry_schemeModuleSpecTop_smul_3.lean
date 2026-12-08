-- Prove2me | solution 3 for QEC.Coding.AlgebraicGeometry.schemeModuleSpecTop_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:25:47.716486+00:00
-- url     : https://prove2.me/submissions/6208b6fc-fa24-42ef-9382-a162e809fd7c

import Definitions.hex_38.hex_b2.Def_QEC_Coding_AlgebraicGeometry_Differentials_SchemeRestrictionCoherence
import Definitions.hex_c8.hex_96.Def_QEC_Coding_AlgebraicGeometry_Differentials_AffineDifferentials
import Definitions.hex_95.hex_2e.Def_QEC_Coding_AlgebraicGeometry_Differentials_AffineRestriction
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry
open CategoryTheory _root_.AlgebraicGeometry Opposite
open scoped _root_.AlgebraicGeometry
noncomputable section
universe u
theorem solution (A : CommRingCat.{u}) (M : (Spec A).Modules)
    (a : A) (s : Γ(M, ⊤)) : a • s = (Scheme.ΓSpecIso A).inv a • s := by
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
  | (try unfold Scheme; try unfold inv; first | rfl | ring | abel | norm_num | simp_all | grind)
