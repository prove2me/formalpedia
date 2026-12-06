-- Prove2me | solution 2 for GlobalTheory.T.kernelOperator_integrable_continuous_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T23:25:50.094356+00:00
-- url     : https://prove2.me/submissions/0724196b-049e-455b-b71b-bec6ccccb26f

import Mathlib
import Definitions.hex_77.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KernelOperatorIntegrableContinuousSmooth
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_9b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KernelOperatorIntegrableContinuousSmoothStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e8.hex_cf.Thm_GlobalTheory_JSW_kerOp_integrable_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (X : Type) [MeasurableSpace X] (ν : Measure X)
    (k : X → ℂ) (γ : X → GL (Fin a) (Cinf E)), IsRapidInf ν k γ → ∀ φ : Sm E a, Continuous φ.1 →
    (∃ C : ℝ, ∀ g, ‖φ.1 g‖ ≤ C) →
      (∀ g, Integrable (fun x => k x * φ.1 (g * infGL E a (γ x))) ν) ∧ Continuous (kerOp ν k γ φ.1) := by
  first | exact @GlobalTheory.JSW.kerOp_integrable_continuous | exact GlobalTheory.JSW.kerOp_integrable_continuous | (intros; apply GlobalTheory.JSW.kerOp_integrable_continuous <;> assumption)
end _root_.GlobalTheory.T
