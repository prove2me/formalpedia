-- Prove2me | solution 1 for Formalism.L2.AlgTh.UnitKernelIntegral.two_units3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T14:47:52.054843+00:00
-- url     : https://prove2.me/submissions/f480ce64-8b3d-41ec-9053-7c42eb10bae4

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_10.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_IsogenyFormulaInstance
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_90.hex_24.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_UnitKer
import Theorems.hex_b3.hex_5e.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_padic_norm_twelve_eq_one_of_five_le
import Theorems.hex_42.hex_8f.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_pick3
import Theorems.hex_1f.hex_df.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_cand3
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close
import Theorems.hex_0f.hex_31.Thm_Formalism_L2_Th1_Top_CalcPAux_em_mem
import Theorems.hex_37.hex_40.Thm_Formalism_L2_Th1_Top_CalcPAux_isUnit_of_norm
import Theorems.hex_49.hex_27.Thm_Formalism_L2_Th1_Top_CalcPAux_norm_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.AlgTh.UnitKernelIntegral
open PowerSeries
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL ptOf px py GaussOne IntS)
open Formalism.L2.Th1.A (logSer expSer wpReg xS)
open Formalism.L2.Th1.C (IntPS IntMv LG Cong mvExp mulBy EndInt PhNormAt IsEndoZ)
open Formalism.L2.Th1.D (normInt)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_lt normZ_one normZ_le norm_one_of_close)
open Formalism.L2.Th1.Top.CalcPAux
open Formalism.G (unitBall)
variable {p : ℕ} [Fact p.Prime] {dK : ℕ} (ι : ℂ ≃+* ℂ_[p])
namespace Formalism.L2.AlgTh.UnitKernelIntegral
theorem _root_.solution (hmod : dK % 4 = 3) (hp : p = 3)
    (hw : ‖ι (omegaK dK)‖ < 1 ∨ ‖ι (omegaK dK) - 1‖ < 1) (α : OO ι hmod) :
    ∃ u v : (OO ι hmod)ˣ, α = u + v := by
  obtain ⟨ha, hb⟩ := norm_le ι hmod α.2
  obtain ⟨r, hr, har⟩ := pick3 hp ha
  obtain ⟨s, hs, hbs⟩ := pick3 hp hb
  obtain ⟨n, h1, h2⟩ := cand3 ι hw r s hr hs
  have hc1 : ‖(em dK ι n).1‖ = 1 := norm_one_of_close h1 (padic_norm_twelve_eq_one_of_five_le hp hr)
  have hc2 : ‖(em dK ι n).2‖ = 1 := norm_one_of_close h2 (padic_norm_twelve_eq_one_of_five_le hp hs)
  have hd1 : ‖α.1.1 - (em dK ι n).1‖ = 1 := by
    refine norm_one_of_close (b := α.1.1 - (r : ℂ_[p])) ?_ har
    rw [show α.1.1 - (em dK ι n).1 - (α.1.1 - (r : ℂ_[p])) = -((em dK ι n).1 - (r : ℂ_[p])) by ring,
      norm_neg]
    exact h1
  have hd2 : ‖α.1.2 - (em dK ι n).2‖ = 1 := by
    refine norm_one_of_close (b := α.1.2 - (s : ℂ_[p])) ?_ hbs
    rw [show α.1.2 - (em dK ι n).2 - (α.1.2 - (s : ℂ_[p])) = -((em dK ι n).2 - (s : ℂ_[p])) by ring,
      norm_neg]
    exact h2
  set c : OO ι hmod := ⟨em dK ι n, em_mem ι hmod n⟩
  have hu : IsUnit c := isUnit_of_norm ι hmod c hc1 hc2
  have hv : IsUnit (α - c) := isUnit_of_norm ι hmod (α - c) hd1 hd2
  refine ⟨hv.unit, hu.unit, ?_⟩
  rw [IsUnit.unit_spec, IsUnit.unit_spec]
  ring
end Formalism.L2.AlgTh.UnitKernelIntegral
