-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx6.Int.cont_gaXi2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:15:34.97275+00:00
-- url     : https://prove2.me/submissions/86073dad-db8b-479e-a4a5-ea34be1678e4

import Mathlib
import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_a6.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CorollaryU1Plain
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_e5.hex_a9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComposeDifferentialOperators
import Definitions.hex_fd.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentComposition_Development
import Definitions.hex_cd.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentComposition_DegPderivMul
import Definitions.hex_d5.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentComposition_Expand
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_e3.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeBoundInBanachSpace
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_51.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactlySupportedBanachModel
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_ce.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WirtingerIntegrationByParts
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Theorems.hex_73.hex_1a.Thm_Formalism_FourierDecayAlt_P_JCTx6_Int_detM_Zu
import Theorems.hex_4f.hex_2f.Thm_Formalism_FourierDecayAlt_P_JCTx6_Int_continuous_slice_integrand
import Theorems.hex_f0.hex_4a.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_unit
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_3c.hex_91.Thm_Formalism_FourierDecayAlt_P_Ux10_Rn_mem
import Theorems.hex_d2.hex_b7.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_Rn
import Theorems.hex_3a.hex_b1.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerA
import Theorems.hex_22.hex_23.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_cornerB
import Theorems.hex_65.hex_ad.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_ell
import Theorems.hex_7d.hex_f7.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromCols
import Theorems.hex_e6.hex_6f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_fromRows
import Theorems.hex_a3.hex_bc.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_inv
import Theorems.hex_d1.hex_25.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_lowW
import Theorems.hex_6a.hex_5f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_strictUpper
import Theorems.hex_02.hex_17.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_subS
import Theorems.hex_23.hex_8e.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_supS
import Theorems.hex_67.hex_3f.Thm_Formalism_FourierDecayAlt_P_Ux10_cont_upper
import Theorems.hex_56.hex_67.Thm_Formalism_FourierDecayAlt_P_Ux10_continuous_psi_comp
import Theorems.hex_e4.hex_87.Thm_Formalism_FourierDecayAlt_P_Ux10_detZj
import Theorems.hex_c6.hex_68.Thm_Formalism_FourierDecayAlt_P_Ux10_det_hMat_ne
import Theorems.hex_7a.hex_fd.Thm_Formalism_FourierDecayAlt_P_Ux3_detZj
import Theorems.hex_9f.hex_ec.Thm_Formalism_FourierDecayAlt_P_Ux6_Rn_mem
import Theorems.hex_36.hex_2f.Thm_Formalism_FourierDecayAlt_P_Ux6_detZj
import Theorems.hex_3b.hex_cf.Thm_Formalism_FourierDecayAlt_P_radical_parametrisation
import Theorems.hex_93.hex_d9.Thm_PI_UnitaryGroupMassFormula_UsCost_det_hMat_ne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerA
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_cornerB
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_ell
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromCols
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_fromRows
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_lowW
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_strictUpper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_subS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_supS
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.cont_upper
attribute [local fun_prop] Formalism.FourierDecayAlt.P.Ux10.continuous_psi_comp



set_option autoImplicit false
open Matrix MvPolynomial
open scoped ComplexConjugate
noncomputable section
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx6 Formalism.FourierDecayAlt.P.JCTx6.Int
open Formalism.FourierDecayAlt.P.Dx2.SL
namespace Formalism.FourierDecayAlt.P.JCTx6.Int
theorem _root_.solution {k ph n ρ : ℕ} (σ : Equiv.Perm (Fin ph)) (d : Fin ph → ℂ) (hd : ∀ i, d i ≠ 0) {t : ℂ}
    (ht : t ≠ 0) (γ : B.Mat k ρ) :
    Continuous fun y : (U.RC k (ph + (n + 1)) ρ × U.RC k (ph + (n + 1)) ρ) × (U.XiH ph (n + 1) σ × (G.UT (n + 1) → ℂ)) =>
      U.gaXi k ρ σ d (y.1, y.2.1) (Zu n t y.2.2) γ := by
  have hR := Formalism.FourierDecayAlt.P.radical_parametrisation
  have h1 : Continuous fun y : (U.RC k (ph + (n + 1)) ρ × U.RC k (ph + (n + 1)) ρ) ×
      (U.XiH ph (n + 1) σ × (G.UT (n + 1) → ℂ)) => (U.Rn k (ph + (n + 1)) ρ y.1.1)⁻¹ :=
    Formalism.FourierDecayAlt.P.Ux10.cont_inv ((Formalism.FourierDecayAlt.P.Ux10.cont_Rn k (ph + (n + 1)) ρ).comp (continuous_fst.comp continuous_fst))
      fun y => (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_unit (Formalism.FourierDecayAlt.P.Ux10.Rn_mem hR k (ph + (n + 1)) ρ y.1.1)).ne_zero
  have h3 : Continuous fun y : (U.RC k (ph + (n + 1)) ρ × U.RC k (ph + (n + 1)) ρ) ×
      (U.XiH ph (n + 1) σ × (G.UT (n + 1) → ℂ)) => U.ZjH σ d y.2.1 (Zu n t y.2.2) :=
    (continuous_slice_integrand σ d t).comp continuous_snd
  have h2 : Continuous fun y : (U.RC k (ph + (n + 1)) ρ × U.RC k (ph + (n + 1)) ρ) ×
      (U.XiH ph (n + 1) σ × (G.UT (n + 1) → ℂ)) => (U.ZjH σ d y.2.1 (Zu n t y.2.2))ᴴ⁻¹ := by
    refine Formalism.FourierDecayAlt.P.Ux10.cont_inv h3.matrix_conjTranspose fun y => ?_
    rw [Matrix.det_conjTranspose, Formalism.FourierDecayAlt.P.Ux10.detZj]
    exact star_ne_zero.2 (mul_ne_zero (Formalism.FourierDecayAlt.P.Ux10.det_hMat_ne σ d hd) (detM_Zu n ht _))
  have h4 : Continuous fun y : (U.RC k (ph + (n + 1)) ρ × U.RC k (ph + (n + 1)) ρ) ×
      (U.XiH ph (n + 1) σ × (G.UT (n + 1) → ℂ)) => U.Rn k (ph + (n + 1)) ρ y.1.2 :=
    (Formalism.FourierDecayAlt.P.Ux10.cont_Rn k (ph + (n + 1)) ρ).comp (continuous_snd.comp continuous_fst)
  unfold U.gaXi U.mMap U.blk3
  fun_prop
end Formalism.FourierDecayAlt.P.JCTx6.Int
