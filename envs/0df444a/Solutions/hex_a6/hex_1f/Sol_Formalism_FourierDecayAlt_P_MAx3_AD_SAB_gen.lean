-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AD.SAB_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:47:13.77407+00:00
-- url     : https://prove2.me/submissions/f04d3050-a5c2-49ba-8621-58452aa99cba

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_b8.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_c_ne
import Theorems.hex_40.hex_83.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_I4__inv_le_ec3ddcea7e44
import Theorems.hex_bf.hex_8b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_norm_Di
import Theorems.hex_5b.hex_d6.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_norm_Dbi
import Theorems.hex_82.hex_66.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_norm_D
import Theorems.hex_1d.hex_0b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_norm_Db
import Theorems.hex_e8.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_CF_mul
import Theorems.hex_b7.hex_74.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_SAB_star
import Theorems.hex_41.hex_2c.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_SAB_mul
import Theorems.hex_99.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_SAB_of_CF
import Theorems.hex_02.hex_2b.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_SAB_scalars
import Theorems.hex_43.hex_ee.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_AD_cf__i_a4f4bac0cd38
import Theorems.hex_3a.hex_81.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_AD_cf__bi_fbe395a9e038
import Theorems.hex_9e.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_cf_Dri
import Theorems.hex_41.hex_2f.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_cf_Drb
import Theorems.hex_e1.hex_e3.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_cf_D
import Theorems.hex_ec.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_cf_Di
import Theorems.hex_1d.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_cf_Db
import Theorems.hex_00.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_cf_Dbi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L MeasureTheory
open ComplexConjugate
noncomputable section
variable {P : M.Par}
variable (hTTp : 0 < P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.AD
theorem _root_.solution {b : A P (DQ P)} (hb : b ∈ bddSet P L) : ∃ C, SAB b C := by
  have hTT := hTTp.le
  rcases hb with (((hb | ⟨f, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨_, SAB_of_CF (cf_ζi hTT hL) (inv_nonneg.2 (Real.sqrt_nonneg _)) fun q => I4.ζinv_le hTTp q⟩
    · exact ⟨_, SAB_of_CF (cf_ζbi hTT hL) (inv_nonneg.2 (Real.sqrt_nonneg _)) fun q => by
        rw [norm_inv, Complex.norm_conj, ← norm_inv]; exact I4.ζinv_le hTTp q⟩
    · exact ⟨1, SAB_of_CF (CF_mul (cf_D hTT hL) (cf_Dbi hTT hL)) zero_le_one fun q => by
        rw [norm_mul, I4.norm_D (hTTp := hTTp) (hL := hL), mul_comm, I4.norm_Dbi (hTTp := hTTp) (hL := hL)]⟩
    · exact ⟨1, SAB_of_CF (CF_mul (cf_Db hTT hL) (cf_Di hTT hL)) zero_le_one fun q => by
        rw [norm_mul, I4.norm_Db (hTTp := hTTp) (hL := hL), mul_comm, I4.norm_Di (hTTp := hTTp) (hL := hL)]⟩
  · classical
    exact ⟨_, SAB_scalars _ (fun π π' => if π = π' then f π else 0) fun π π' => by
      have e : kap P (DQ P) f = Matrix.diagonal fun π => algebraMap ℂ (DQ P).Pr (f π) := rfl
      rw [e, Matrix.diagonal_apply]; split_ifs <;> simp⟩
  · classical
    have hS := SAB_scalars (SS P (DQ P) i)
      (fun π' π => if M.Up P i π π' then ((Real.sqrt (M.Nrm P i π) : ℝ) : ℂ) else 0)
      (fun π' π => by simp only [SS, Matrix.of_apply]; split_ifs <;> simp)
    have hD := SAB_of_CF (CF_mul (cf_Drb hTT hL) (cf_Dri hTT hL)) zero_le_one fun q => by
      rw [norm_mul, norm_prod, norm_prod]
      simp only [Complex.norm_conj, norm_inv]
      rw [← Finset.prod_mul_distrib]
      exact le_of_eq (Finset.prod_eq_one fun l _ => mul_inv_cancel₀ (norm_ne_zero_iff.2 (I4.c_ne q l)))
    exact ⟨_, SAB_mul hD hS⟩
  · classical
    have hS := SAB_scalars (SS P (DQ P) i)
      (fun π' π => if M.Up P i π π' then ((Real.sqrt (M.Nrm P i π) : ℝ) : ℂ) else 0)
      (fun π' π => by simp only [SS, Matrix.of_apply]; split_ifs <;> simp)
    have hD := SAB_of_CF (CF_mul (cf_Drb hTT hL) (cf_Dri hTT hL)) zero_le_one fun q => by
      rw [norm_mul, norm_prod, norm_prod]
      simp only [Complex.norm_conj, norm_inv]
      rw [← Finset.prod_mul_distrib]
      exact le_of_eq (Finset.prod_eq_one fun l _ => mul_inv_cancel₀ (norm_ne_zero_iff.2 (I4.c_ne q l)))
    exact ⟨_, SAB_star (SAB_mul hD hS)⟩
end Formalism.FourierDecayAlt.P.MAx3.AD
