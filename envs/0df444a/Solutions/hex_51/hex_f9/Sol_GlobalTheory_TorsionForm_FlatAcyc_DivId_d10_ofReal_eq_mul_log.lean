-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.DivId.d10_ofReal_eq_mul_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:50.980366+00:00
-- url     : https://prove2.me/submissions/2afc8b82-d27d-4af3-a6dd-a491cc9396b8

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_65.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10OfRealEqMulLog
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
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
theorem _root_.solution {g : ℕ} {H : (Fin g → ℂ) → ℝ} {z : Fin g → ℂ}
    (hH : DifferentiableAt ℝ H z) (h0 : H z ≠ 0) (v : Fin g → ℂ) :
    d10 (fun z' => (H z' : ℂ)) z v = (H z : ℂ) * d10 (fun z' => (Real.log (H z') : ℂ)) z v := by
  have h1 : fderiv ℝ (fun z' => (H z' : ℂ)) z = Complex.ofRealCLM.comp (fderiv ℝ H z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z hH.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun z' => (Real.log (H z') : ℂ)) z =
      Complex.ofRealCLM.comp ((H z)⁻¹ • fderiv ℝ H z) :=
    (Complex.ofRealCLM.hasFDerivAt.comp z (hH.hasFDerivAt.log h0)).fderiv
  have h0' : (H z : ℂ) ≠ 0 := by exact_mod_cast h0
  simp only [d10, h1, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_inv]
  field_simp
end GlobalTheory.TorsionForm.FlatAcyc.DivId
