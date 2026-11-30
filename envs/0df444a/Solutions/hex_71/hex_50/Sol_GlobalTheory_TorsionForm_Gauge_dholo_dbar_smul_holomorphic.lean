-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.dholo_dbar_smul_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:09:58.269379+00:00
-- url     : https://prove2.me/submissions/0f04db82-d31a-4e76-ba9c-f0f5d93af489

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_12.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometry
import Theorems.hex_fc.hex_11.Thm_GlobalTheory_TorsionForm_Gauge_fderiv_real_I_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open Filter Topology Set
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.Gauge
theorem _root_.solution {m : ℕ} {φ : Pt E g → ℂ} {s : Pt E g → Ext m} {P : Pt E g}
    (hφ : DifferentiableAt ℂ φ P) (hs : DifferentiableAt ℝ s P) (v : Pt E g) :
    d10 (fun Q => φ Q • s Q) P v = φ P • d10 s P v + fderiv ℝ φ P v • s P ∧
    d01 (fun Q => φ Q • s Q) P v = φ P • d01 s P v := by
  have hφR : DifferentiableAt ℝ φ P := hφ.restrictScalars ℝ
  have e : fderiv ℝ (fun Q => φ Q • s Q) P = φ P • fderiv ℝ s P + (fderiv ℝ φ P).smulRight (s P) :=
    fderiv_smul hφR hs
  have hI := fderiv_real_I_smul hφ v
  constructor
  · funext S
    simp only [d10, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, hI, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  · funext S
    simp only [d01, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearMap.smulRight_apply, hI, Pi.add_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
end GlobalTheory.TorsionForm.Gauge
