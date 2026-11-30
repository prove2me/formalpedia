-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Fibrewise.differentiableAt_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:49:33.014461+00:00
-- url     : https://prove2.me/submissions/78d30353-c5fb-437b-963a-3bbe0f84b452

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
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Fibrewise
open GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Fibrewise
theorem _root_.solution {m : ℕ} (k : Fin m) {r : Pt E g → Ext m} {P : Pt E g}
    (hr : DifferentiableAt ℝ r P) : DifferentiableAt ℝ (fun Q => wedge k (r Q)) P := by
  unfold wedge
  refine differentiableAt_pi.2 fun S => ?_
  by_cases hk : k ∈ S
  · simp only [hk, if_true]
    exact (differentiableAt_pi.1 hr _).const_mul _
  · simp only [hk, if_false]
    exact differentiableAt_const _
end GlobalTheory.TorsionForm.Fibrewise
