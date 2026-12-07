-- Prove2me | solution 2 for GlobalTheory.QcSub.subNat_comp_subIncl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:17:35.971901+00:00
-- url     : https://prove2.me/submissions/8262855f-7259-4663-be62-621a01c6a018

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
