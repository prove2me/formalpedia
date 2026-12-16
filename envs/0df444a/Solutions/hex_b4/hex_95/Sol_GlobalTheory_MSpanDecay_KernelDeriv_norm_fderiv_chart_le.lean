-- Prove2me | solution 1 for GlobalTheory.MSpanDecay.KernelDeriv.norm_fderiv_chart_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:03:50.51549+00:00
-- url     : https://prove2.me/submissions/3b1194a8-8916-4e24-a6a0-cca9fa733ebc

import Mathlib
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_d8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelSetDiagNormOne
import Definitions.hex_45.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspRapidDecaySiegelGLOfFinite
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSmoothAdelicFunctions
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WordAppendSingle
import Definitions.hex_2d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KSpan
import Definitions.hex_80.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormToLMulLe
import Definitions.hex_c0.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasFDerivAtRealChartRapidKernelOperator
import Theorems.hex_5e.hex_34.Thm_GlobalTheory_MSpanDecay_KernelDeriv_fderiv_chart_apply
import Theorems.hex_bc.hex_a2.Thm_GlobalTheory_AltConv_norm_toL_mul_le
import Theorems.hex_ff.hex_69.Thm_GlobalTheory_AutGrowth_norm_toL_mul_le
import Theorems.hex_20.hex_e0.Thm_GlobalTheory_HCF_ModGrowth_norm_toL_mul_le
import Theorems.hex_59.hex_14.Thm_GlobalTheory_MSpanDecay_ColConvGrowth_norm_toL_mul_le
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.MSpanDecay GlobalTheory.MSpanDecay.KernelDeriv
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.MSpanDecay.KernelDeriv
theorem _root_.solution {G : GA E a → ℂ} (hG : G ∈ Sm E a) (g : GA E a) (v : GL (Fin a) (Cinf E)) :
    ‖fderiv ℝ (chart G g) (toL v.val)‖ ≤
      (a : ℝ) * ‖toL (v⁻¹).val‖ * ‖fderiv ℝ (chart G (g * infGL E a v)) (oneL E a)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun V => ?_
  rw [fderiv_chart_apply hG g v V]
  have h := ColConvGrowth.norm_toL_mul_le (v⁻¹).val (Matrix.of V)
  calc ‖lieD (toL ((v⁻¹).val * Matrix.of V)) G (g * infGL E a v)‖
      ≤ ‖fderiv ℝ (chart G (g * infGL E a v)) (oneL E a)‖ * ‖toL ((v⁻¹).val * Matrix.of V)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (chart G (g * infGL E a v)) (oneL E a)‖ * ((a : ℝ) * ‖toL (v⁻¹).val‖ * ‖V‖) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring
end GlobalTheory.MSpanDecay.KernelDeriv
