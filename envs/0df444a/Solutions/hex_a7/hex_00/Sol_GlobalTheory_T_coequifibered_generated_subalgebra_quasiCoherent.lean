-- Prove2me | solution 1 for GlobalTheory.T.coequifibered_generated_subalgebra_quasiCoherent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T21:05:34.837856+00:00
-- url     : https://prove2.me/submissions/0f628624-d2a4-42fe-9587-6a695d92e322

import Mathlib
import Definitions.hex_f7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoequifiberedGeneratedSubalgebraQuasiCoherent
import Definitions.hex_d3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubNatCompSubIncl
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoequifiberedGeneratedSubalgebraQuasiCoherentStatement
import Theorems.hex_ab.hex_31.Thm_GlobalTheory_QcSub_coequifibered_subNat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits Opposite GlobalTheory.QcSub
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) (F : X.Opensᵒᵖ ⥤ CommRingCat) (α : X.presheaf ⟶ F), ((Scheme.AffineZariskiSite.toOpensFunctor X).op.whiskerLeft α).Coequifibered → ∀ {ι : Type} (V : ι → X.Opens) (T : ∀ j, Set (F.obj (op (V j)))), (∀ W : X.Opens, IsAffineOpen W → ∀ (f : Γ(X, W)) (a : F.obj (op W)), (F.map (homOfLE (X.basicOpen_le f)).op).hom a ∈ sub F α V T (X.basicOpen f) → ∃ m : ℕ, (α.app (op W)).hom f ^ m * a ∈ sub F α V T W) → (subNat F α V T).Coequifibered := by
  first | exact @GlobalTheory.QcSub.coequifibered_subNat | exact GlobalTheory.QcSub.coequifibered_subNat | (intros; apply GlobalTheory.QcSub.coequifibered_subNat <;> assumption)
end _root_.GlobalTheory.T
