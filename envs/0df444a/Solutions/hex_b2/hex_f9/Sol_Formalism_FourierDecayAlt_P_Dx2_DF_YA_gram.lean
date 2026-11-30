-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.DF.YA_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:23:39.721145+00:00
-- url     : https://prove2.me/submissions/fd28ba5f-82ee-424d-a45a-af262777b51f

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Theorems.hex_49.hex_a2.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_piX_ne
import Theorems.hex_4d.hex_0c.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_neg_right
import Theorems.hex_a4.hex_1f.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_neg_left
import Theorems.hex_4a.hex_2a.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_rsmul_left
import Theorems.hex_9a.hex_70.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_rsmul_right
import Theorems.hex_fa.hex_b6.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_DF_herm_z__54032ba00121
import Theorems.hex_d6.hex_e6.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_add_left
import Theorems.hex_79.hex_50.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_add_right
import Theorems.hex_8e.hex_b2.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_smul_left
import Theorems.hex_b9.hex_f4.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_smul_right
import Theorems.hex_b1.hex_0b.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_sub_left
import Theorems.hex_2a.hex_c4.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_sub_right
import Theorems.hex_70.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_add_left
import Theorems.hex_86.hex_82.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_add_right
import Theorems.hex_0e.hex_a9.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_neg_left
import Theorems.hex_18.hex_68.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_neg_right
import Theorems.hex_68.hex_b3.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_smul_left
import Theorems.hex_bd.hex_53.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_sub_left
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_62.hex_1d.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_add_left
import Theorems.hex_03.hex_ee.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_add_right
import Theorems.hex_67.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_smul_left
import Theorems.hex_88.hex_d6.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_smul_right
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_ce.hex_d2.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_add_left
import Theorems.hex_99.hex_bf.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_add_right
import Theorems.hex_f4.hex_f9.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_smul_left
import Theorems.hex_f0.hex_12.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_smul_right
import Theorems.hex_14.hex_40.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_sub_left
import Theorems.hex_86.hex_ae.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_sub_right
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_3a.hex_fc.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_add_left
import Theorems.hex_d2.hex_6a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_add_right
import Theorems.hex_fa.hex_5a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_left
import Theorems.hex_cd.hex_53.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_right
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_6f.hex_75.Thm_PI_StabSplit_UnipW_herm_add_left
import Theorems.hex_70.hex_3a.Thm_PI_StabSplit_UnipW_herm_add_right
import Theorems.hex_6b.hex_2c.Thm_PI_StabSplit_UnipW_herm_sub_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.DF
variable {k r : ℕ}
variable {k r : ℕ}
variable {z' ν' : Fin (2 * r + k + 1) → ℂ} {s : ℝ}
variable (π : Equiv.Perm (Fin (r + 1))) (d : Fin (r + 1) → ℂ)
namespace Formalism.FourierDecayAlt.P.Dx2.DF
theorem _root_.solution (hz : inWb k r z') (hν : inWb k r ν') (hs : 0 < s)
    (hzz : herm (Hpk k r) z' z' = -((s : ℂ) ^ 2)) (hνz : herm (Hpk k r) ν' z' = 0)
    (hνν : herm (Hpk k r) ν' ν' = 1) (hd : ∀ a, d a ≠ 0) (a0 b0 : Fin r)
    (ha : π (Fin.last r) = a0.castSucc) (hb : π b0.castSucc = Fin.last r) (i j : (Fin r ⊕ Fin r) ⊕ Fin 2) :
    herm (Hpk k r) (YA π d z' ν' s a0 b0 i) (YA π d z' ν' s a0 b0 j) =
      herm (Hpk k r) (uB z' ν' i) (uB z' ν' j) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hne : ∀ b : Fin r, b ≠ b0 → π b.castSucc ≠ Fin.last r := by
    intro b hb' h; rw [← hb] at h; exact hb' (Fin.castSucc_injective _ (π.injective h))
  have hdl := hd (Fin.last r)
  have hdb := hd b0.castSucc
  have hdl' : conj (d (Fin.last r)) ≠ 0 := by simpa using hdl
  have hdb' : conj (d b0.castSucc) ≠ 0 := by simpa using hdb
  have hzν := herm_zν hνz
  rcases i with ((b | b) | i) <;> rcases j with ((c | c) | j)
  all_goals try fin_cases i
  all_goals try fin_cases j
  · by_cases hb0 : b = b0 <;> by_cases hc0 : c = b0
    · subst hb0 hc0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · subst hb0; have h2 := hne c hc0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hc0, Ne.symm hc0, piX_ne π h2 ha, (piX_ne π h2 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · subst hc0; have h1 := hne b hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, Ne.symm hb0, piX_ne π h1 ha, (piX_ne π h1 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · have h1 := hne b hb0; have h2 := hne c hc0
      simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, hc0, piX_inj π h1 h2, piX_ne π h1 ha, piX_ne π h2 ha]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
  · by_cases hb0 : b = b0 <;> by_cases hc0 : c = b0
    · subst hb0 hc0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · subst hb0; have h2 := hne c hc0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hc0, Ne.symm hc0, piX_ne π h2 ha, (piX_ne π h2 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · subst hc0; have h1 := hne b hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, Ne.symm hb0, piX_ne π h1 ha, (piX_ne π h1 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · have h1 := hne b hb0; have h2 := hne c hc0
      simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, hc0, piX_inj π h1 h2, piX_ne π h1 ha, piX_ne π h2 ha]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
  · by_cases hb0 : b = b0
    · subst hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · have h1 := hne b hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, piX_ne π h1 ha, (piX_ne π h1 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
  · by_cases hb0 : b = b0
    · subst hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · have h1 := hne b hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, piX_ne π h1 ha, (piX_ne π h1 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
  · by_cases hb0 : b = b0 <;> by_cases hc0 : c = b0
    · subst hb0 hc0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · subst hb0; have h2 := hne c hc0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hc0, Ne.symm hc0, piX_ne π h2 ha, (piX_ne π h2 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · subst hc0; have h1 := hne b hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, Ne.symm hb0, piX_ne π h1 ha, (piX_ne π h1 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · have h1 := hne b hb0; have h2 := hne c hc0
      simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, hc0, piX_inj π h1 h2, piX_ne π h1 ha, piX_ne π h2 ha]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
  · by_cases hb0 : b = b0 <;> by_cases hc0 : c = b0
    · subst hb0 hc0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · subst hb0; have h2 := hne c hc0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hc0, Ne.symm hc0, piX_ne π h2 ha, (piX_ne π h2 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · subst hc0; have h1 := hne b hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, Ne.symm hb0, piX_ne π h1 ha, (piX_ne π h1 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · have h1 := hne b hb0; have h2 := hne c hc0
      simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, hc0, piX_inj π h1 h2, piX_ne π h1 ha, piX_ne π h2 ha]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
  · by_cases hb0 : b = b0
    · subst hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · have h1 := hne b hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, piX_ne π h1 ha, (piX_ne π h1 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
  · by_cases hb0 : b = b0
    · subst hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · have h1 := hne b hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, piX_ne π h1 ha, (piX_ne π h1 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
  · by_cases hb0 : c = b0
    · subst hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · have h1 := hne c hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, piX_ne π h1 ha, (piX_ne π h1 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
  · by_cases hb0 : c = b0
    · subst hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · have h1 := hne c hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, piX_ne π h1 ha, (piX_ne π h1 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
  · by_cases hb0 : c = b0
    · subst hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · have h1 := hne c hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, piX_ne π h1 ha, (piX_ne π h1 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
  · by_cases hb0 : c = b0
    · subst hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
    · have h1 := hne c hb0; simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal, hb0, piX_ne π h1 ha, (piX_ne π h1 ha).symm]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
  · simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
  · simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
  · simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
  · simp [YA, uB, B2x4.herm_smul_left, B2x4.herm_smul_right, herm_rsmul_left, herm_rsmul_right, B2x4.herm_add_left, B2x4.herm_add_right, B2x4.herm_sub_left, B2x4.herm_sub_right, herm_neg_left, herm_neg_right, h_w_ee hz, h_w_ee hν, h_w_es hz, h_w_es hν, h_ee_w hz, h_ee_w hν, h_es_w hz, h_es_w hν, hzz, hνz, hνν, hzν, Complex.conj_ofReal]; all_goals (try split_ifs with hh) <;> (try subst hh) <;> (try field_simp) <;> (try ring_nf) <;> (try simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]) <;> (try field_simp) <;> (try ring) <;> (try simp [hd])
end Formalism.FourierDecayAlt.P.Dx2.DF
