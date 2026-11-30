-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Fibrewise.superconn_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:58:16.104671+00:00
-- url     : https://prove2.me/submissions/895de01b-bc00-4132-8220-807dccf6e049

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_f3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconnOfPeriodStatement
import Definitions.hex_cf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibnizStatement
import Definitions.hex_8c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionWedgeAnticommuteStatement
import Definitions.hex_a1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDifferentialDualBasisCancelStatement
import Definitions.hex_08.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVanishingLocalProductDecompositionStatement
import Definitions.hex_83.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFibreAgreement
import Theorems.hex_01.hex_a2.Thm_GlobalTheory_TorsionForm_Fibrewise_superconn_zero
import Theorems.hex_89.hex_c4.Thm_GlobalTheory_TorsionForm_Pullback_superconn_add
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TorsionForm_superconn_add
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
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Fibrewise
open GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Fibrewise
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
    (u : ℝ) {ι : Type} (t : Finset ι) (F : ι → Pt E g → Ext (n + n + g)) (P : Pt E g)
    (hF : ∀ k ∈ t, DifferentiableAt ℝ (F k) P) :
    superconn τ h β u (fun Q => ∑ k ∈ t, F k Q) P = ∑ k ∈ t, superconn τ h β u (F k) P := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using superconn_zero τ h β u P
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    have hd : DifferentiableAt ℝ (fun Q => ∑ k ∈ t, F k Q) P :=
      DifferentiableAt.fun_sum fun k hk => hF k (Finset.mem_insert_of_mem hk)
    have e := superconn_add τ h β u (hF a (Finset.mem_insert_self a t)) hd
    beta_reduce at e
    rw [e, ih fun k hk => hF k (Finset.mem_insert_of_mem hk)]
end GlobalTheory.TorsionForm.Fibrewise
