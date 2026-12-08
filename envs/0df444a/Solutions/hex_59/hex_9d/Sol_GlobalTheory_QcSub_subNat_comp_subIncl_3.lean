-- Prove2me | solution 3 for GlobalTheory.QcSub.subNat_comp_subIncl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:59:25.003031+00:00
-- url     : https://prove2.me/submissions/9a0a21de-932e-4991-80b3-7396f054acb5

import Mathlib
import Definitions.hex_d3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubNatCompSubIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits Opposite
open GlobalTheory GlobalTheory.QcSub
variable {X : Scheme.{0}} (F : X.Opensᵒᵖ ⥤ CommRingCat) (α : X.presheaf ⟶ F)
variable {ι : Type} (V : ι → X.Opens) (T : ∀ j, Set (F.obj (op (V j))))
theorem solution :
    subNat F α V T ≫ subIncl F α V T = (Scheme.AffineZariskiSite.toOpensFunctor X).op.whiskerLeft α := by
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
  | (try unfold subNat; try unfold subIncl; try unfold Scheme.AffineZariskiSite.toOpensFunctor; first | rfl | ring | abel | norm_num | simp_all | grind)
