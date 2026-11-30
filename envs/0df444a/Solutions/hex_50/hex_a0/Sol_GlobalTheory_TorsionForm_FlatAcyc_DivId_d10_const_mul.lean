-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.DivId.d10_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:45.642994+00:00
-- url     : https://prove2.me/submissions/a5e9439d-8cf9-4861-974d-fc23f4d49f6d

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_65.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10OfRealEqMulLog
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_38.hex_49.Thm_GlobalTheory_TorsionForm_FlatAcyc_dz_mul_leibniz
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.DivId
namespace GlobalTheory.TorsionForm.FlatAcyc.DivId
theorem _root_.solution {g : ℕ} (c : ℂ) {F : (Fin g → ℂ) → ℂ}
    {P : Fin g → ℂ} (hF : DifferentiableAt ℝ F P) (v : Fin g → ℂ) :
    d10 (fun Q => c * F Q) P v = c * d10 F P v := by
  rw [dz_mul_leibniz (differentiableAt_const c) hF]
  simp [d10]
end GlobalTheory.TorsionForm.FlatAcyc.DivId
