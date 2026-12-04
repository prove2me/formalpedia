-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG.val_eq_of_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:02:48.684709+00:00
-- url     : https://prove2.me/submissions/abca5a72-520e-4db2-a887-a6956afe46ef

import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_c6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationScalesHeisenbergMeasure
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Definitions.hex_85.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGBetaInfAbs
import Theorems.hex_c8.hex_9e.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_continuous_bg
import Theorems.hex_cc.hex_15.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_int_w_bg
import Theorems.hex_4e.hex_04.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_integrable_w_mul
import Theorems.hex_f1.hex_53.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_NDG_eq_zero_of_tests
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_sub
import Theorems.hex_ea.hex_4b.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_sub
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
import Theorems.hex_31.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
open Formalism.FourierDecayAlt.B
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
theorem _root_.solution [SFinite μ] {β : ℝ × ℝ → ℂ} (hβ : ContinuousOn β Quad) {la la' : X → ℝ}
    (hl : Measurable la) (hl' : Measurable la') {Φ : X → ℂ} (hΦ : Integrable Φ μ)
    (hA : ∀ w₁ w₂ : ℝ → ℝ, IsTest w₁ → IsTest w₂ →
      ∫ τ : ℝ × ℝ, ((w₁ τ.1 * w₂ τ.2 : ℝ) : ℂ) * β τ = ∫ p, om w₁ (la p) * om w₂ (-la' p) * Φ p ∂μ) :
    β (1, 1) = ∫ p, bxi la la' (1, 1) p * Φ p ∂μ := by
  have hg := continuous_bg (μ := μ) hl hl' hΦ
  have hz := eq_zero_of_tests (h := fun τ => β τ - bg μ la la' Φ τ) (hβ.sub hg.continuousOn)
    fun w₁ w₂ h₁ h₂ => by
      have e : ∀ τ : ℝ × ℝ, ((w₁ τ.1 * w₂ τ.2 : ℝ) : ℂ) * (β τ - bg μ la la' Φ τ) =
          ((w₁ τ.1 * w₂ τ.2 : ℝ) : ℂ) * β τ - ((w₁ τ.1 * w₂ τ.2 : ℝ) : ℂ) * bg μ la la' Φ τ :=
        fun τ => mul_sub _ _ _
      show ∫ τ : ℝ × ℝ, ((w₁ τ.1 * w₂ τ.2 : ℝ) : ℂ) * (β τ - bg μ la la' Φ τ) = 0
      rw [integral_congr_ae (Eventually.of_forall e),
        integral_sub (integrable_w_mul h₁ h₂ hβ) (integrable_w_mul h₁ h₂ hg.continuousOn), hA w₁ w₂ h₁ h₂,
        int_w_bg hl hl' hΦ h₁ h₂, sub_self]
  exact sub_eq_zero.1 hz
end Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
