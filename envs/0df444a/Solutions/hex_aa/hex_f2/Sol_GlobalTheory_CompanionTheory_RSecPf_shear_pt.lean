-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSecPf.shear_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:17:20.825108+00:00
-- url     : https://prove2.me/submissions/3db2759b-3dec-4a9a-8477-e28b1f7ce94a

import Mathlib
import Definitions.hex_10.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinFamilyHeightBoundStatement
import Definitions.hex_ca.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightRightTranslateCompactBoundStatement
import Definitions.hex_00.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzHeightMajorantIntegrableStatement
import Definitions.hex_d3.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightPowerIntegrableWeylOrbitStatement
import Definitions.hex_7c.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnDifferentiableOnIntegralStatement
import Definitions.hex_b3.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterContinuousUnitStatement
import Definitions.hex_f4.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftCommutesLeviEmbeddingStatement
import Definitions.hex_29.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientLeviEquivarianceStatement
import Definitions.hex_b8.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShiftUnipotentLeviCommutatorStatement
import Definitions.hex_64.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientUnipotentLeviInvarianceStatement
import Definitions.hex_93.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentreCharacterQuadraticTraceStatement
import Definitions.hex_e7.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicUnipotentLeviFactorStatement
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_5b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMulRight
import Definitions.hex_92.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularSectionOfHeights
import Theorems.hex_db.hex_a3.Thm_GlobalTheory_CompanionTheory_RSecPf_rpow_le_add
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_9a.hex_83.Thm_GlobalTheory_Eis_rpow_le_add
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_81.hex_a8.Thm_GlobalTheory_RegSch_CentreWeilComm_IsDer_at
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSecPf
variable {D : D7} {n ρ p : ℕ}
namespace GlobalTheory.CompanionTheory.RSecPf
theorem _root_.solution {a b τ τ₁ τ₂ W₁ W₂ c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (h₁ : τ₁ ≤ τ) (h₂ : τ ≤ τ₂)
    (hW₁ : a ^ τ₁ * c ≤ W₁ * b ^ τ₁) (hW₂ : a ^ τ₂ * c ≤ W₂ * b ^ τ₂) :
    a ^ τ * c ≤ (W₁ + W₂) * (b ^ τ₁ + b ^ τ₂) := by
  have hr : 0 < a / b := div_pos ha hb
  have e : ∀ t : ℝ, a ^ t = (a / b) ^ t * b ^ t := fun t => by
    rw [← Real.mul_rpow hr.le hb.le, div_mul_cancel₀ _ hb.ne']
  have key : ∀ {t W : ℝ}, a ^ t * c ≤ W * b ^ t → (a / b) ^ t * c ≤ W := fun {t W} h => by
    have hbt : 0 < b ^ t := Real.rpow_pos_of_pos hb t
    rw [e t] at h
    have : (a / b) ^ t * c * b ^ t ≤ W * b ^ t := by linarith [h]
    exact le_of_mul_le_mul_right this hbt
  have k₁ := key hW₁
  have k₂ := key hW₂
  have n₁ : 0 ≤ W₁ := (mul_nonneg (Real.rpow_nonneg hr.le _) hc).trans k₁
  have n₂ : 0 ≤ W₂ := (mul_nonneg (Real.rpow_nonneg hr.le _) hc).trans k₂
  have h3 : (a / b) ^ τ * c ≤ W₁ + W₂ := by
    have := mul_le_mul_of_nonneg_right (rpow_le_add hr h₁ h₂) hc
    linarith
  have h4 : b ^ τ ≤ b ^ τ₁ + b ^ τ₂ := rpow_le_add hb h₁ h₂
  have hbt : 0 ≤ b ^ τ := Real.rpow_nonneg hb.le _
  calc a ^ τ * c = (a / b) ^ τ * c * b ^ τ := by rw [e τ]; ring
    _ ≤ (W₁ + W₂) * b ^ τ := mul_le_mul_of_nonneg_right h3 hbt
    _ ≤ (W₁ + W₂) * (b ^ τ₁ + b ^ τ₂) := mul_le_mul_of_nonneg_left h4 (add_nonneg n₁ n₂)
end GlobalTheory.CompanionTheory.RSecPf
