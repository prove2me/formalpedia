-- Prove2me | solution 1 for GlobalTheory.JSW.integral_fderiv_chart_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:28:11.90095+00:00
-- url     : https://prove2.me/submissions/d411842a-39c3-47ad-a1f8-d831b12b0708

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_8c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFderivChartEqOf
import Definitions.hex_90.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RapidlyDecreasingKernelMulAdjointConjCoefficientStatement
import Definitions.hex_94.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFderivRealLieChartEqSumKernelOperators
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_96.hex_a0.Thm_GlobalTheory_JSW_integral_fderiv_chart_eq_of
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_65.hex_9d.Thm_GlobalTheory_T_rapidlyDecreasingKernel_mul_adjointConjCoefficient
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSW
namespace GlobalTheory.JSW
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (X : Type) [MeasurableSpace X] (ν : Measure X)
    (k : X → ℂ) (γ : X → GL (Fin a) (Cinf E)), IsRapidInf ν k γ → ∀ φ : Sm E a,
    (∀ i, ∃ C : ℝ, ∀ g, ‖(lie E a (lieBasis E a i) φ).1 g‖ ≤ C) → ∀ g,
      ∫ x, k x • (fderiv ℝ (chart φ.1 g) (toL (γ x).val)).comp (rmul (toL (γ x).val)) ∂ν =
        ∑ p, kerOp ν (fun x => k x * adCoef (γ x) p) γ (lie E a (lieBasis E a p.1) φ).1 g • lieCoord E a p.2 :=
  fun E _ _ _ a X _ ν k γ hk φ hb g =>
    integral_fderiv_chart_eq_of ν k γ (fun p => GlobalTheory.T.rapidlyDecreasingKernel_mul_adjointConjCoefficient E a X ν k γ hk p) φ hb g
end GlobalTheory.JSW
