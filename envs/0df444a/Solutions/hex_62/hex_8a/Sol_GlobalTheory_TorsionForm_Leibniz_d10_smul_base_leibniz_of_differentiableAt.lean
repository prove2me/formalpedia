-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Leibniz.d10_smul_base_leibniz_of_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:23:47.880698+00:00
-- url     : https://prove2.me/submissions/4fd8d15b-0b63-439a-9a47-bba901b7d3c4

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibniz
import Theorems.hex_e9.hex_8f.Thm_GlobalTheory_TorsionForm_Leibniz_fderiv_fst_smul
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
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Leibniz
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g m : ℕ}
namespace GlobalTheory.TorsionForm.Leibniz
theorem _root_.solution {φ : E → ℂ} {σ : Pt E g → Ext m} {P : Pt E g}
    (hφ : DifferentiableAt ℝ φ P.1) (hσ : DifferentiableAt ℝ σ P) (v : Pt E g) :
    d10 (fun Q : Pt E g => φ Q.1 • σ Q) P v = φ P.1 • d10 σ P v + d10 φ P.1 v.1 • σ P := by
  unfold d10
  rw [fderiv_fst_smul hφ hσ, fderiv_fst_smul hφ hσ]
  simp only [Prod.smul_fst, smul_add, smul_sub, smul_smul, sub_smul]
  funext S
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring
end GlobalTheory.TorsionForm.Leibniz
