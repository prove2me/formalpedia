-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FibreSq.hasFDerivAt_foComm_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:32:59.044125+00:00
-- url     : https://prove2.me/submissions/c7da5cbe-9e67-4632-a4c7-069899356df2

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FibreSq
open GlobalTheory.TorsionForm
variable {V K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype K] {m : ℕ}
namespace GlobalTheory.TorsionForm.FibreSq
theorem _root_.solution (c : V → ℂ) (ε : Ext m →L[ℂ] Ext m) (v : V → V) (ρ : V → ℂ)
    (s : V → Ext m) (P : V) (hρ : DifferentiableAt ℝ (fderiv ℝ ρ) P) (hs : DifferentiableAt ℝ s P)
    (hc : DifferentiableAt ℝ c P) (hv : DifferentiableAt ℝ v P) :
    DifferentiableAt ℝ (fun Q => (c Q * fderiv ℝ ρ Q (v Q)) • ε (s Q)) P ∧ ∀ w,
      fderiv ℝ (fun Q => (c Q * fderiv ℝ ρ Q (v Q)) • ε (s Q)) P w =
        (fderiv ℝ c P w * fderiv ℝ ρ P (v P)) • ε (s P) +
        (c P * fderiv ℝ (fderiv ℝ ρ) P w (v P)) • ε (s P) +
        (c P * fderiv ℝ ρ P (fderiv ℝ v P w)) • ε (s P) +
        (c P * fderiv ℝ ρ P (v P)) • ε (fderiv ℝ s P w) := by
  have h1 := hρ.hasFDerivAt.clm_apply hv.hasFDerivAt
  have h2 := hc.hasFDerivAt.mul h1
  have h3 : HasFDerivAt (fun Q => ε (s Q)) ((ε.restrictScalars ℝ).comp (fderiv ℝ s P)) P :=
    (ε.restrictScalars ℝ).hasFDerivAt.comp P hs.hasFDerivAt
  have h4 : HasFDerivAt (fun Q => (c Q * fderiv ℝ ρ Q (v Q)) • ε (s Q)) _ P := h2.smul h3
  refine ⟨h4.differentiableAt, fun w => ?_⟩
  rw [h4.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply, Pi.mul_apply, smul_eq_mul]
  module
end GlobalTheory.TorsionForm.FibreSq
