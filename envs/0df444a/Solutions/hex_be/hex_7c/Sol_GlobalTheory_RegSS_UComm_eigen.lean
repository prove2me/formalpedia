-- Prove2me | solution 1 for GlobalTheory.RegSS.UComm.eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:19:28.648013+00:00
-- url     : https://prove2.me/submissions/a415819c-0781-4fed-aad9-a599d6d6af0d

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_32.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupCommutantScalars
import Theorems.hex_1c.hex_c0.Thm_GlobalTheory_RegSS_UComm_proj_mulVec
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_RegSS_UComm_refl_mul_self
import Theorems.hex_78.hex_7a.Thm_GlobalTheory_RegSS_UComm_refl_unitary
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.UComm
variable {A : Type} [Field A] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.RegSS.UComm
theorem _root_.solution [CharZero A] (σ : A →+* A) (hσ : ∀ x, σ (σ x) = x) {J : Matrix n n A} (hH : IsHerm σ J)
    (a : Matrix n n A) (hcomm : ∀ g ∈ UJ σ J, (g : Matrix n n A) * a = a * (g : Matrix n n A))
    (v : n → A) (hv : hform σ J v v ≠ 0) : ∃ μ : A, a *ᵥ v = μ • v := by
  let g : GL n A := ⟨refl σ J v, refl σ J v, refl_mul_self σ J v hv, refl_mul_self σ J v hv⟩
  have hg : g ∈ UJ σ J := refl_unitary σ hσ hH v hv
  have h1 : refl σ J v * a = a * refl σ J v := hcomm g hg
  have hc : -(2 / hform σ J v v) ≠ 0 := neg_ne_zero.2 (div_ne_zero two_ne_zero hv)
  have h2 : proj σ J v * a = a * proj σ J v := by
    simp only [refl, add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul] at h1
    exact smul_right_injective _ hc (add_left_cancel h1)
  have h3 := congrArg (· *ᵥ v) h2
  simp only [← mulVec_mulVec, proj_mulVec, mulVec_smul] at h3
  refine ⟨(hform σ J v v)⁻¹ * hform σ J v (a *ᵥ v), ?_⟩
  rw [mul_smul, h3, smul_smul, inv_mul_cancel₀ hv, one_smul]
end GlobalTheory.RegSS.UComm
