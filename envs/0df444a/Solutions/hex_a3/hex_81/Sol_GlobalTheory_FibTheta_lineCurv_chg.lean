-- Prove2me | solution 1 for GlobalTheory.FibTheta.lineCurv_chg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:41:04.916858+00:00
-- url     : https://prove2.me/submissions/ccc74224-10ad-4f03-8304-8ab6af5ade13

import Mathlib
import Definitions.hex_26.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaF
import Definitions.hex_69.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientCurvatureStatement
import Definitions.hex_b1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernFormPullback
import Definitions.hex_39.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernAtOneEq
import Definitions.hex_ba.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernIsometricEq
import Definitions.hex_44.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOmegaFormReal
import Definitions.hex_82.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricIsometricOfIsometry
import Definitions.hex_e2.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondChernDegreeFubiniStudyLine
import Definitions.hex_cf.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FsOne
import Definitions.hex_e6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_C1FDetMetricEqChernOne
import Theorems.hex_5e.hex_26.Thm_GlobalTheory_FibTheta_curv_chg
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.FibLine
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.FibTheta
variable {n m : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {r : Type} [Fintype r] [DecidableEq r]
namespace GlobalTheory.FibTheta
theorem _root_.solution {K G A : E → Matrix r r ℂ} {z : E} (hG : MContDiffAt 2 G z) (hu : IsUnit (G z).det)
    (hA : ∀ i j, AnalyticAt ℂ (fun w => A w i j) z) (hAu : IsUnit (A z).det)
    (hK : K =ᶠ[𝓝 z] fun w => chg (A w) (G w)) (w : r → ℂ) : lineCurv K z w = lineCurv G z (A z *ᵥ w) := by
  funext ξ η
  rw [lineCurv, lineCurv, curv_chg hG hu hA hAu hK, hK.eq_of_nhds, form_chg, form_chg, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hAu]
end GlobalTheory.FibTheta
