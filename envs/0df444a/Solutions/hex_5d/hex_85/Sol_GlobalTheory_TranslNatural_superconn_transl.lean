-- Prove2me | solution 1 for GlobalTheory.TranslNatural.superconn_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:25:03.23668+00:00
-- url     : https://prove2.me/submissions/5ec428a9-c1b2-43b3-9184-7d6fd8d69fba

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
import Definitions.hex_24.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslation
import Theorems.hex_54.hex_b8.Thm_GlobalTheory_TranslNatural_fderiv_transl_vert
import Theorems.hex_01.hex_49.Thm_GlobalTheory_TranslNatural_fderiv_transl_hor
import Theorems.hex_d8.hex_98.Thm_GlobalTheory_TranslNatural_d10_comp_transl_eq_of_isPeriodMap
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_TranslNatural_d01_comp_transl_eq_of_isPeriodMap
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TranslNatural
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TranslNatural
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} {B : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ)
    (x : Fl g) (s : Pt E g → Ext (n + n + g)) {P : Pt E g}, P.1 ∈ B →
    superconn τ (fun Q => h (transl τ x Q)) β u (fun Q => s (transl τ x Q)) P =
      superconn τ h β u s (transl τ x P) := by
  intro E _ _ g n B τ hτ h β u x s P hP
  have e1 : ∀ v, d10 (fun Q => s (transl τ x Q)) P v =
      d10 s (transl τ x P) (fderiv ℝ (transl τ x) P v) := d10_comp_transl_eq_of_isPeriodMap hτ x hP s
  have e2 : ∀ v, d10 (fun Q => (Real.log (h (transl τ x Q)) : ℂ)) P v =
      d10 (fun Q => (Real.log (h Q) : ℂ)) (transl τ x P) (fderiv ℝ (transl τ x) P v) :=
    d10_comp_transl_eq_of_isPeriodMap hτ x hP (fun Q => (Real.log (h Q) : ℂ))
  have e3 : ∀ v, d01 (fun Q => s (transl τ x Q)) P v =
      d01 s (transl τ x P) (fderiv ℝ (transl τ x) P v) := d01_comp_transl_eq_of_isPeriodMap hτ x hP s
  have e4 : (transl τ x P).1 = P.1 := rfl
  simp only [superconn, nablaE, dbarV, dbarAdj, pointDifference, e1, e2, e3, e4,
    fderiv_transl_hor hτ x hP, fderiv_transl_vert hτ x hP]
end GlobalTheory.TranslNatural
