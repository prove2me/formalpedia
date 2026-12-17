-- Prove2me | solution 1 for GlobalTheory.FibTheta.curv_chg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:17:37.49595+00:00
-- url     : https://prove2.me/submissions/439d61cd-1237-4805-bc74-1b9d3f3bf969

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
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_f6.hex_42.Thm_GlobalTheory_HermFrame_curv_changeFrame
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_23.hex_6b.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_CutData_dbar_eq_zero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
    (hK : K =ᶠ[𝓝 z] fun w => chg (A w) (G w)) (ξ η : E) : curv K z ξ η = (A z)⁻¹ * curv G z ξ η * A z := by
  have hA2 : MContDiffAt 2 A z := fun a b => (hA a b).contDiffAt.restrict_scalars ℝ
  have hA0 : ∀ᶠ x in 𝓝 z, ∀ η, mdbar A x η = 0 := by
    have hev : ∀ᶠ x in 𝓝 z, ∀ a b, AnalyticAt ℂ (fun w => A w a b) x :=
      eventually_all.2 fun a => eventually_all.2 fun b => (hA a b).eventually_analyticAt
    filter_upwards [hev] with x hx η
    ext a b
    rw [mdbar_apply, GlobalTheory.dbar_eq_zero (hx a b).differentiableAt]
    rfl
  have hGe : K =ᶠ[𝓝 z] fun u => (A u)ᵀ * G u * (A u)ᴴᵀ := hK
  rw [curv_congr hGe, curv_changeFrame hG hu hA2 hAu hA0]
end GlobalTheory.FibTheta
