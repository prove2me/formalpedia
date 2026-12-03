-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.Rad.trivial_of_u_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:28:07.227484+00:00
-- url     : https://prove2.me/submissions/a3a1ab73-2964-4957-9e42-7c1efd3d66ef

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
import Theorems.hex_22.hex_83.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_herm_sum_left
import Theorems.hex_07.hex_04.Thm_Formalism_FourierDecayAlt_P_Dx2_DF_fvec_cs
import Theorems.hex_a0.hex_d2.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_isUnit_G
import Theorems.hex_82.hex_ee.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_N_sub_S
import Theorems.hex_95.hex_ce.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_fvec_cs
import Theorems.hex_2e.hex_78.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_y_ee
import Theorems.hex_35.hex_96.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_entry
import Theorems.hex_ba.hex_6b.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_Rad_rel_uu__3da56ac86867
import Theorems.hex_33.hex_5d.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_pos_cases
import Theorems.hex_d6.hex_46.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_decompX
import Theorems.hex_c2.hex_6f.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_mulVec
import Theorems.hex_8e.hex_b2.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_smul_left
import Theorems.hex_b1.hex_0b.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_sub_left
import Theorems.hex_68.hex_b3.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_smul_left
import Theorems.hex_bd.hex_53.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_sub_left
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_67.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_smul_left
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_02.hex_60.Thm_Formalism_FourierDecayAlt_P_C2x2_isUnit_det_monomialMatrix
import Theorems.hex_73.hex_73.Thm_Formalism_FourierDecayAlt_P_C2x7_N_sub_S
import Theorems.hex_92.hex_4f.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_mulVec
import Theorems.hex_f4.hex_f9.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_smul_left
import Theorems.hex_14.hex_40.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_sub_left
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_fa.hex_5a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_left
import Theorems.hex_fb.hex_a5.Thm_Formalism_FourierDecayAlt_P_unipotent_map_frame
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_e5.hex_d2.Thm_PI_StabPairsW_herm_sum_left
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
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.Rad
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
  {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
  {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hZ : Zhat k r D.z D.z' γ = C2.monoP w d) (hB : w (Fin.last r) = Fin.last r)
include hγ hd hZ hB
namespace Formalism.FourierDecayAlt.P.Dx2.Rad
theorem _root_.solution {ρ : B.Mat k r} (hρ : ρ ∈ C6.Rset γ) (hu1 : C2.uMap k r D.z ρ = 1) : ρ = 1 := by
  have hu := isUnit_G hγ
  have hP := Formalism.FourierDecayAlt.P.C2x2.isUnit_det_monomialMatrix w d hd
  have hγ' : γᴴ * Hpk k r * γ = Hpk k r := hγ
  have hρU : ρᴴ * Hpk k r * ρ = Hpk k r := hρ.1.1

  have hF := ((Formalism.FourierDecayAlt.P.unipotent_map_frame k r D.z ⟨D.z_mem, D.T_pos⟩).1 ρ (N_sub_S D.z hρ.1)).1
  have hee : ∀ b : Fin r, ρ *ᵥ DF.ee k r b = DF.ee k r b := by
    intro b
    have := hF b.castSucc
    rw [hu1, fvec_cs] at this
    rw [this]
    simp [Matrix.one_apply, ite_smul, Finset.sum_ite_eq', fvec_cs]

  have hu' : C2.uMap k r D.z' (γ⁻¹ * ρ * γ) = 1 := by
    have e := rel_uu' D hρ hγ
    rw [hu1, Matrix.conjTranspose_one, Matrix.one_mul, hZ] at e
    calc C2.uMap k r D.z' (γ⁻¹ * ρ * γ) = (C2.monoP w d)⁻¹ * (C2.monoP w d * C2.uMap k r D.z' (γ⁻¹ * ρ * γ)) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
      _ = 1 := by rw [e, Matrix.nonsing_inv_mul _ hP]
  have hF' := ((Formalism.FourierDecayAlt.P.unipotent_map_frame k r D.z' ⟨D.z'_mem, D.T'_pos⟩).1 _ (N_sub_S D.z' hρ.2)).1
  have hy : ∀ b : Fin r, ρ *ᵥ yv γ b = yv γ b := by
    intro b
    have := hF' b.castSucc
    rw [hu', fvec_cs] at this
    have h1 : (γ⁻¹ * ρ * γ) *ᵥ DF.ee k r b = DF.ee k r b := by
      rw [this]; simp [Matrix.one_apply, ite_smul, Finset.sum_ite_eq', fvec_cs]
    have h2 : ρ *ᵥ yv γ b = γ *ᵥ ((γ⁻¹ * ρ * γ) *ᵥ DF.ee k r b) := by
      rw [yv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
    rw [h2, h1]; rfl

  have hW : ∀ j : Fin (2 * r + k + 1), r ≤ j.val → j.val ≤ r + k → ρ *ᵥ bvec j = bvec j := by
    intro j hj1 hj2
    set t := ρ *ᵥ bvec j - bvec j with ht
    have htX : ∀ i : Fin (2 * r + k + 1), r ≤ i.val → t i = 0 := by
      intro i hi
      rw [ht, Pi.sub_apply, ← entry, hρ.1.2.2 i j hj1 hj2 hi]
      simp [bvec, Pi.single_apply, eq_comm]
    have hty : ∀ b : Fin r, herm (Hpk k r) t (yv γ b) = 0 := by
      intro b
      rw [ht, B2x4.herm_sub_left]
      conv_lhs => rw [← hy b]
      rw [B2x4.herm_mulVec, hρU, hy b, sub_self]
    have hc : ∀ c : Fin r, t (eI k r c) = 0 := by
      intro c
      have := hty ((sX hB).symm c)
      rw [decompX t htX, DF.herm_sum_left] at this
      simp only [B2x4.herm_smul_left] at this
      rw [Finset.sum_eq_single c] at this
      · rw [DF.herm_symm' (yv γ _), y_ee D hZ hB, Equiv.apply_symm_apply, if_pos rfl] at this
        have hdn := hd ((sX hB).symm c).castSucc
        have : t (eI k r c) * star (d ((sX hB).symm c).castSucc) = 0 := this
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd (star_eq_zero.mp h) hdn
      · intro c' _ hc'
        rw [DF.herm_symm' (yv γ _), y_ee D hZ hB, Equiv.apply_symm_apply, if_neg hc']; simp
      · simp
    have ht0 : t = 0 := by
      rw [decompX t htX]; simp [hc]
    rw [ht, sub_eq_zero] at ht0; exact ht0

  have hno : ∀ q : Fin (2 * r + k + 1) → ℂ, (∀ c : Fin r, q (esI k r c) = 0) → ρ *ᵥ q = q := by
    intro q hq
    have eq : q = ∑ i, q i • bvec i := by
      funext m; simp [Finset.sum_apply, bvec, Pi.single_apply]
    rw [eq, Matrix.mulVec_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Matrix.mulVec_smul]
    rcases pos_cases i with ⟨c, rfl⟩ | ⟨h1, h2⟩ | ⟨c, rfl⟩
    · rw [show bvec (eI k r c) = DF.ee k r c from rfl, hee c]
    · rw [hW i h1 h2]
    · rw [hq c]; simp

  have hes : ∀ c : Fin r, ρ *ᵥ DF.es k r c = DF.es k r c := by
    intro c
    set b := (sX hB).symm c
    have hdb := hd b.castSucc
    set q := yv γ b - d b.castSucc • DF.es k r c with hq
    have hq0 : ∀ c' : Fin r, q (esI k r c') = 0 := by
      intro c'
      rw [hq, Pi.sub_apply, ← DF.herm_ee (yv γ b) c', y_ee D hZ hB, Pi.smul_apply]
      simp only [DF.es, bvec, Pi.single_apply, DF.esI_inj, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases h : c' = c
      · subst h; simp [b]
      · have : ¬ (c' = sX hB b) := by simp [b, h]
        simp [this, h]
    have e1 : d b.castSucc • DF.es k r c = yv γ b - q := by rw [hq]; abel
    have e2 : ρ *ᵥ (d b.castSucc • DF.es k r c) = d b.castSucc • DF.es k r c := by
      rw [e1, Matrix.mulVec_sub, hy b, hno q hq0]
    rw [Matrix.mulVec_smul] at e2
    exact smul_right_injective _ hdb e2

  ext i j
  rw [entry ρ i j]
  rcases pos_cases j with ⟨c, rfl⟩ | ⟨h1, h2⟩ | ⟨c, rfl⟩
  · rw [show bvec (eI k r c) = DF.ee k r c from rfl, hee c]; simp [Matrix.one_apply, DF.ee, bvec, Pi.single_apply, eq_comm]
  · rw [hW j h1 h2]; simp [Matrix.one_apply, bvec, Pi.single_apply, eq_comm]
  · rw [show bvec (esI k r c) = DF.es k r c from rfl, hes c]; simp [Matrix.one_apply, DF.es, bvec, Pi.single_apply, eq_comm]
end Formalism.FourierDecayAlt.P.Dx2.Rad
