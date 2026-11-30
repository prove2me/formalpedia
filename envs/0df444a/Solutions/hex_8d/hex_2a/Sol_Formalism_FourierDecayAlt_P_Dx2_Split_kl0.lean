-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.Split.kl0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:23:23.662133+00:00
-- url     : https://prove2.me/submissions/11c24f8e-d30c-4b37-bce9-510f8284c0ee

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
import Theorems.hex_63.hex_8a.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_skewOf_TX
import Theorems.hex_ea.hex_6e.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_Split_rev_zero__33471e206491
import Theorems.hex_e7.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_Split_rev_succ__c2781edb4d2c
import Theorems.hex_ef.hex_a5.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_wvec_apply
import Theorems.hex_67.hex_9d.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_ut_eq
import Theorems.hex_ff.hex_5c.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_castM_apply
import Theorems.hex_d1.hex_9d.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_pos0
import Theorems.hex_4b.hex_b9.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posX
import Theorems.hex_0a.hex_39.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posV
import Theorems.hex_61.hex_5a.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posS
import Theorems.hex_0e.hex_3b.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_posL
import Theorems.hex_29.hex_6e.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_lhs_form
import Theorems.hex_dd.hex_1a.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_rhs_form
import Theorems.hex_f2.hex_84.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_hrn_form
import Theorems.hex_46.hex_0b.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_vecMul_block3_first_coords
import Theorems.hex_2e.hex_21.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_vecMul_block3_middle_coords
import Theorems.hex_92.hex_f9.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_vecMul_block3_last_coord
import Theorems.hex_9a.hex_ad.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_rowP
import Theorems.hex_19.hex_22.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_star_column_components
import Theorems.hex_52.hex_2f.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_mul_unitriangular_castSucc_col
import Theorems.hex_61.hex_ce.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_mul_unitriangular_last_col
import Theorems.hex_37.hex_37.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_Cm_cs
import Theorems.hex_08.hex_df.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_Cm_last
import Theorems.hex_c2.hex_f8.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_Z_cc
import Theorems.hex_8c.hex_67.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_Z_cl
import Theorems.hex_7c.hex_82.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_Z_lc
import Theorems.hex_c8.hex_5f.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_Z_ll
import Theorems.hex_ca.hex_2c.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_dot_symm
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_d4.hex_12.Thm_Formalism_FourierDecayAlt_P_Ux2_block3_apply
import Theorems.hex_2f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Ux2_hpkBlocks
import Theorems.hex_00.hex_d9.Thm_Formalism_FourierDecayAlt_P_Ux2_mat_ext_eB
import Theorems.hex_b2.hex_a2.Thm_Formalism_FourierDecayAlt_P_Ux2_skewOf_ct
import Theorems.hex_48.hex_cd.Thm_Formalism_FourierDecayAlt_P_Ux2_skewOf_diag
import Theorems.hex_93.hex_28.Thm_Formalism_FourierDecayAlt_P_Ux2_wMat_mul_apply
import Theorems.hex_1c.hex_ef.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_apply
import Theorems.hex_9a.hex_b9.Thm_Formalism_FourierDecayAlt_P_Ux3_hpkBlocks
import Theorems.hex_70.hex_71.Thm_Formalism_FourierDecayAlt_P_Ux3_rn_eq
import Theorems.hex_f7.hex_9a.Thm_Formalism_FourierDecayAlt_P_Ux3_wMat_conjTranspose
import Theorems.hex_0a.hex_87.Thm_Formalism_FourierDecayAlt_P_Ux3_wMat_mul_apply
import Theorems.hex_b9.hex_27.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_apply
import Theorems.hex_1f.hex_6d.Thm_Formalism_FourierDecayAlt_P_Ux4_hpkBlocks
import Theorems.hex_b6.hex_c7.Thm_Formalism_FourierDecayAlt_P_Ux4_hpk_conjTranspose
import Theorems.hex_aa.hex_52.Thm_Formalism_FourierDecayAlt_P_Ux4_wMat_conjTranspose
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_49.hex_88.Thm_PI_StabPairsW_hpk_conjTranspose
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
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
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.Split
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.Dx2.Split
theorem _root_.solution (x1 : U.RC k 1 (j + ρ)) (x : U.RC k j ρ) :
    D.castM (by omega : 1 + (j + ρ) = (j + 1) + ρ) (U.Rn k 1 (j + ρ) x1 * U.embG k 1 (j + ρ) (U.Rn k j ρ x)) =
      U.Rn k (j + 1) ρ (TX x1 x) * U.muP k (j + 1) ρ (Um x1) := by
  rw [lhs_form, rhs_form, ut_eq, skewOf_TX]
  apply Ux2.mat_ext_eB (k := k) (j := j + 1) (ρ := ρ)
  intro x y
  rw [castM_apply, Ux3.block3_apply]
  have e1 := (star_column_components x1).1
  have e2 := (star_column_components x1).2.1
  have e3 := (star_column_components x1).2.2
  rcases x with ((a | v) | b) <;> rcases y with ((a' | v') | b')
  · cases a using Fin.cases with
    | zero =>
      cases a' using Fin.cases with
      | zero => simp only [pos0, Ux3.block3_apply]; simp [Um]
      | succ a' =>
        simp only [pos0, posX, Ux3.block3_apply]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.neg_mul]
        rw [rowP, hrn_form, vecMul_block3_first_coords, e1, e2, e3]
        simp [Um]
        done
    | succ a =>
      cases a' using Fin.cases with
      | zero => simp only [posX, pos0, Ux3.block3_apply]; simp [Um]
      | succ a' => simp only [posX, Ux3.block3_apply]; simp [Um, Ux3.rn_eq, Ux3.block3_apply]
  · cases a using Fin.cases with
    | zero =>
      simp only [pos0, posV, Ux3.block3_apply]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.neg_mul]
      rw [rowP, hrn_form, vecMul_block3_middle_coords, e1, e2, e3, Matrix.mul_assoc, Ux3.wMat_mul_apply, rev_zero']
      simp only [TX, Cm, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fin.lastCases_last, Matrix.mulVec, Pi.star_apply, star_sub, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
        zero_add, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, star_sum, star_mul', sub_mul, Finset.sum_sub_distrib,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (γ := Fin j)]
      congr 1
      rw [sub_eq_add_neg]; congr 2
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro l _; ring
    | succ a =>
      simp only [posX, posV, Ux3.block3_apply]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.neg_apply, Ux3.rn_eq, Ux3.block3_apply]
      rw [Matrix.mul_assoc, Ux3.wMat_mul_apply, Matrix.mul_assoc, Ux3.wMat_mul_apply, rev_succ']
      simp [TX, Cm, Matrix.mul_apply]
  · cases a using Fin.cases with
    | zero =>
      cases b' using Fin.lastCases with
      | last =>
        simp only [pos0, posL, Ux3.block3_apply]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]
        rw [Matrix.mul_assoc (G.wMat (j + 1)), Ux3.wMat_mul_apply (n := j + 1), rev_zero', mul_unitriangular_last_col]
        simp only [Z_lc, Z_ll]
        have hw1 : G.wMat 1 = 1 := by ext a b; fin_cases a; fin_cases b; simp [G.wMat]
        rw [hw1, Matrix.one_mul]
        have hH : (Hpk k ρ)ᴴ = Hpk k ρ := Ux4.hpk_conjTranspose k ρ
        have hw : (G.wMat j)ᴴ = G.wMat j := Ux4.wMat_conjTranspose j
        have hS : (U.skewOf x.2)ᴴ = -U.skewOf x.2 := Ux2.skewOf_ct x.2
        set c := Matrix.of x.1 with hc
        set S := U.skewOf x.2 with hSdef
        set Cl := cV x1 - c *ᵥ cS x1 with hCl
        set P := star (cX x1) ⬝ᵥ (G.wMat j *ᵥ cS x1) with hP
        set Q0 := star (cV x1) ⬝ᵥ (Hpk k ρ *ᵥ cV x1) with hQ0
        set B0 := star (cV x1) ⬝ᵥ (Hpk k ρ *ᵥ (c *ᵥ cS x1)) with hB0
        set Cc := star (cS x1) ⬝ᵥ (S *ᵥ cS x1) with hCc
        set E0 := star (c *ᵥ cS x1) ⬝ᵥ (Hpk k ρ *ᵥ (c *ᵥ cS x1)) with hE0

        have hL1 : ((Matrix.of x1.1)ᴴ * Hpk k (j + ρ) * Matrix.of x1.1) 0 0 =
            star (c1v x1) ⬝ᵥ (Hpk k (j + ρ) *ᵥ c1v x1) := by
          simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Matrix.of_apply, c1v,
            Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro l _; ring
        have hL2 : star (c1v x1) ⬝ᵥ (Hpk k (j + ρ) *ᵥ c1v x1) = star P + Q0 + P := by
          rw [Matrix.dotProduct_mulVec, Ux3.hpkBlocks k j ρ]
          simp only [dotProduct]
          rw [← (U.eB k j ρ).sum_comp]
          simp only [Fintype.sum_sum_type, vecMul_block3_first_coords, vecMul_block3_middle_coords, vecMul_block3_last_coord, e1, e2, e3]
          simp only [Matrix.vecMul_zero, Pi.zero_apply, zero_add, add_zero]
          have h1 : star P = Matrix.vecMul (star (cS x1)) (G.wMat j) ⬝ᵥ cX x1 := by
            rw [hP, ← Matrix.dotProduct_mulVec]
            have := dot_symm (G.wMat j) (cS x1) (cX x1)
            rw [hw] at this
            rw [this, Matrix.dotProduct_mulVec]
          have h2 : Q0 = Matrix.vecMul (star (cV x1)) (Hpk k ρ) ⬝ᵥ cV x1 := by rw [hQ0, Matrix.dotProduct_mulVec]
          have h3 : P = Matrix.vecMul (star (cX x1)) (G.wMat j) ⬝ᵥ cS x1 := by rw [hP, Matrix.dotProduct_mulVec]
          rw [h1, h2, h3]
          simp only [dotProduct, c1v, cX, cV, cS]
        have hLHS : ((-(1 / 2 : ℂ)) • ((Matrix.of x1.1)ᴴ * Hpk k (j + ρ) * Matrix.of x1.1) + U.skewOf x1.2) 0 0 =
            (-(1 / 2 : ℂ)) * (star P + Q0 + P) + Complex.I * (s1 x1 : ℂ) := by
          rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hL1, hL2, Ux2.skewOf_diag]; rfl
        rw [hLHS]

        have hsum : ∑ b : Fin j, ((-(1 / 2 : ℂ)) * Matrix.vecMul (star Cl) (Hpk k ρ * c) b - star (nc x1 x b)) * cS x1 b =
            (-(1 / 2 : ℂ)) * (Matrix.vecMul (star Cl) (Hpk k ρ * c) ⬝ᵥ cS x1) - star (nc x1 x) ⬝ᵥ cS x1 := by
          simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc, Pi.star_apply]
        rw [hsum]
        have hN : star (nc x1 x) ⬝ᵥ cS x1 = P + Cc + (1 / 2 : ℂ) * B0 := by
          simp only [nc, star_add, star_sub, star_smul, Matrix.star_mulVec, Matrix.conjTranspose_mul, hH, hw, hS,
            Matrix.conjTranspose_conjTranspose, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
          rw [← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec]
          have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
          rw [Ux2.skewOf_ct, Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, h2]
          rw [hP, hCc, hB0, hSdef, hc]; ring
        have hC1 : Matrix.vecMul (star Cl) (Hpk k ρ * c) ⬝ᵥ cS x1 = B0 - E0 := by
          rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, hCl, star_sub, sub_dotProduct, Matrix.star_mulVec]
          rw [hB0, hE0, Matrix.star_mulVec]
        have hC2 : star Cl ⬝ᵥ (Hpk k ρ *ᵥ Cl) = Q0 - B0 - star B0 + E0 := by
          have hsB : star B0 = star (c *ᵥ cS x1) ⬝ᵥ (Hpk k ρ *ᵥ cV x1) := by
            have := dot_symm (Hpk k ρ) (c *ᵥ cS x1) (cV x1)
            rw [hH] at this
            rw [hB0, this]
          rw [hsB, hCl, star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
          rw [hQ0, hB0, hE0]; ring
        rw [hN, hC1, hC2]
        have hCre : Cc.re = 0 := by
          have h1 := dot_symm S (cS x1) (cS x1)
          rw [hS, Matrix.neg_mulVec, dotProduct_neg, ← hCc] at h1
          have h2 := congrArg Complex.re h1
          simp at h2
          linarith
        have hq : (q2L x1 x : ℂ) = (s1 x1 : ℂ) + (P.im : ℂ) + (Cc.im : ℂ) + (B0.im : ℂ) := by
          simp [q2L, hP, hCc, hB0, hc, hSdef]
        rw [hq]
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hCre] <;> ring
      | cast b' =>
        simp only [pos0, posS, Ux3.block3_apply]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.neg_mul, Matrix.neg_apply]
        rw [rowP, hrn_form, vecMul_block3_last_coord, e1, e2, e3, Matrix.mul_assoc (G.wMat (j + 1)), Ux3.wMat_mul_apply, rev_zero',
          mul_unitriangular_castSucc_col, Z_lc]
        have hH : (Hpk k ρ)ᴴ = Hpk k ρ := Ux4.hpk_conjTranspose k ρ
        have hw : (G.wMat j)ᴴ = G.wMat j := Ux4.wMat_conjTranspose j
        have hS : (U.skewOf x.2)ᴴ = -U.skewOf x.2 := Ux2.skewOf_ct x.2
        have key : -(Matrix.vecMul (star (cX x1)) (G.wMat j) + Matrix.vecMul (star (cV x1)) (Hpk k ρ * Matrix.of x.1) +
            Matrix.vecMul (star (cS x1)) ((-(1 / 2 : ℂ)) • ((Matrix.of x.1)ᴴ * Hpk k ρ * Matrix.of x.1) + U.skewOf x.2)) =
            (-(1 / 2 : ℂ)) • Matrix.vecMul (star (cV x1 - Matrix.of x.1 *ᵥ cS x1)) (Hpk k ρ * Matrix.of x.1) -
              star (nc x1 x) := by
          simp only [nc, star_add, star_sub, star_smul, Matrix.star_mulVec, Matrix.conjTranspose_mul, hH, hw, hS,
            Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_neg, Matrix.add_vecMul, Matrix.sub_vecMul,
            Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
          rw [h2]
          module
        have := congrFun key b'
        simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply] at this
        exact this
    | succ a =>
      cases b' using Fin.lastCases with
      | last =>
        simp only [posX, posL, Ux3.block3_apply]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]
        rw [Matrix.mul_assoc, Ux3.wMat_mul_apply, rev_succ', mul_unitriangular_last_col]
        simp only [Z_cc, Z_cl]
        show cX x1 a = _
        have hv : (((-(1 / 2 : ℂ)) • ((Matrix.of x.1)ᴴ * Hpk k ρ * Matrix.of x.1) + U.skewOf x.2) *ᵥ cS x1) +
            (-(1 / 2 : ℂ)) • (((Matrix.of x.1)ᴴ * Hpk k ρ) *ᵥ (cV x1 - Matrix.of x.1 *ᵥ cS x1)) + nc x1 x =
            G.wMat j *ᵥ cX x1 := by
          simp only [nc, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
          module
        have := congrFun hv a.rev
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, wvec_apply, Fin.rev_rev] at this
        rw [← this]
        simp [Matrix.mulVec, dotProduct, add_assoc]
      | cast b' =>
        simp only [posX, posS, Ux3.block3_apply]
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Ux3.rn_eq, Ux3.block3_apply]
        rw [Ux3.wMat_mul_apply]
        rw [Matrix.mul_assoc (G.wMat (j + 1)), Ux3.wMat_mul_apply, rev_succ', mul_unitriangular_castSucc_col, Z_cc]
  ·
    cases a' using Fin.cases with
    | zero => simp only [posV, pos0, Ux3.block3_apply]; simp
    | succ a' => simp only [posV, posX, Ux3.block3_apply]; simp [Ux3.rn_eq, Ux3.block3_apply]
  ·
    simp only [posV, Ux3.block3_apply]; simp [Ux3.rn_eq, Ux3.block3_apply]
  ·
    cases b' using Fin.lastCases with
    | last =>
      simp only [posV, posL, Ux3.block3_apply]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, mul_unitriangular_last_col, Matrix.of_apply, Cm_cs, Cm_last]
      simp [c1v, cV, Matrix.mulVec, dotProduct]
    | cast b' =>
      simp only [posV, posS, Ux3.block3_apply]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, mul_unitriangular_castSucc_col, Matrix.of_apply, Cm_cs, Ux3.rn_eq, Ux3.block3_apply]
  ·
    cases b using Fin.lastCases with
    | last =>
      cases a' using Fin.cases with
      | zero => simp only [posL, pos0, Ux3.block3_apply]; simp
      | succ a' => simp only [posL, posX, Ux3.block3_apply]; simp
    | cast b =>
      cases a' using Fin.cases with
      | zero => simp only [posS, pos0, Ux3.block3_apply]; simp
      | succ a' => simp only [posS, posX, Ux3.block3_apply]; simp [Ux3.rn_eq, Ux3.block3_apply]
  ·
    cases b using Fin.lastCases with
    | last => simp only [posL, posV, Ux3.block3_apply]; simp
    | cast b => simp only [posS, posV, Ux3.block3_apply]; simp [Ux3.rn_eq, Ux3.block3_apply]
  ·
    cases b using Fin.lastCases with
    | last =>
      cases b' using Fin.lastCases with
      | last => simp only [posL, Ux3.block3_apply]; simp [Ut0]
      | cast b' => simp only [posL, posS, Ux3.block3_apply]; simp [Ut0]
    | cast b =>
      cases b' using Fin.lastCases with
      | last => simp only [posS, posL, Ux3.block3_apply]; simp [Ut0, c1v, cS]
      | cast b' => simp only [posS, Ux3.block3_apply]; simp [Ut0, Ux3.rn_eq, Ux3.block3_apply]
end Formalism.FourierDecayAlt.P.Dx2.Split
