-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.dz_conj_eq_conj_dbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:34.806689+00:00
-- url     : https://prove2.me/submissions/c126f48a-bfa0-4b28-9361-7ce510c92226

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V]
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {φ : V → ℂ} {P : V} (hφ : DifferentiableAt ℝ φ P) (v : V) :
    d10 (fun Q => (starRingEnd ℂ) (φ Q)) P v = (starRingEnd ℂ) (d01 φ P v) := by
  have : fderiv ℝ (fun Q => (starRingEnd ℂ) (φ Q)) P =
      (Complex.conjCLE.toContinuousLinearMap).comp (fderiv ℝ φ P) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp P hφ.hasFDerivAt).fderiv
  simp only [d10, d01, this, ContinuousLinearMap.comp_apply, smul_eq_mul]
  simp [map_add, map_mul, map_ofNat]
  ring
end GlobalTheory.TorsionForm.FlatAcyc
