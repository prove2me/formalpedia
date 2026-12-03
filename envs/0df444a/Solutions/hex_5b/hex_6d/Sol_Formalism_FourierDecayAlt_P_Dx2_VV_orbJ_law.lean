-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.VV.orbJ_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:31:09.530905+00:00
-- url     : https://prove2.me/submissions/5dc2c895-2b7e-4b3d-b587-070038a93972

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
import Theorems.hex_e3.hex_1a.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_isUnit_of_N
import Theorems.hex_3a.hex_95.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_isUnit_of_G
import Theorems.hex_62.hex_9d.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_ae_inSS
import Theorems.hex_f6.hex_c5.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_mp_Tp
import Theorems.hex_05.hex_8d.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_integrand_Tp
import Theorems.hex_c3.hex_86.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_cut_Tp
import Theorems.hex_5d.hex_c2.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_cut_Tq
import Theorems.hex_87.hex_d2.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_CinL_apply
import Theorems.hex_70.hex_5b.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_CinL_inv
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_67.hex_8c.Thm_Formalism_FourierDecayAlt_P_B5_ae_inSS
import Theorems.hex_8e.hex_5c.Thm_Formalism_FourierDecayAlt_P_B7_ae_inSS
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.VV
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (S : B.RealPlaceData k r Wp Wq)
variable {hA nA hB nB : B.Mat k r}
namespace Formalism.FourierDecayAlt.P.Dx2.VV
theorem _root_.solution (hhA : hA ∈ UWset k r S.z) (hnA : nA ∈ Nset k r) (hfA : ∀ b, nA *ᵥ fvec k r S.z b = fvec k r S.z b)
    (hhB : hB ∈ UWset k r S.z') (hnB : nB ∈ Nset k r) (hfB : ∀ b, nB *ᵥ fvec k r S.z' b = fvec k r S.z' b)
    {γ : B.Mat k r} (uγ : IsUnit γ.det) (μR : Measure (Mt k r))
    (hInd : IndepAt S ((hA * nA)⁻¹ * γ * (hB * nB)) (μR.map (conjA hA nA))) (F : B.Mat k r → (Wq →L[ℂ] Wp)) :
    CinL S hA hB (Formalism.FourierDecayAlt.D.orbJ S ((hA * nA)⁻¹ * γ * (hB * nB)) (μR.map (conjA hA nA)) F) =
      Formalism.FourierDecayAlt.D.orbJ S γ μR F := by
  have uA := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_G hhA.1
  have uB := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_G hhB.1
  have vA := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_N hnA
  have vB := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_N hnB
  have hmp := mp_Tp S hhA hnA hhB hnB
  have hemb : MeasurableEmbedding (Tp hA nA hB nB) := (Te uA vA uB vB).measurableEmbedding
  have hae := Formalism.FourierDecayAlt.P.Dx2.OrbJ.ae_inSS S
  set γ1 := (hA * nA)⁻¹ * γ * (hB * nB) with hγ1

  have hint : ∀ θ : B.SS k r → ℝ, ∀ᵐ p ∂S.μSS,
      CinL S hA hB (θ (Tp hA nA hB nB p) • Formalism.FourierDecayAlt.D.orbIntegrand S γ1 F p) =
        θ (Tp hA nA hB nB p) • Formalism.FourierDecayAlt.D.orbIntegrand S γ F (Tp hA nA hB nB p) := by
    intro θ
    filter_upwards [hae] with p hp
    rw [integrand_Tp S uA uB hhA hnA hfA hhB hnB hfB F γ p hp, (CinL S hA hB).map_smul_of_tower, CinL_apply]

  have tr1 : ∀ θ : B.SS k r → ℝ, Integrable (fun q => θ q • Formalism.FourierDecayAlt.D.orbIntegrand S γ F q) S.μSS →
      Integrable (fun p => θ (Tp hA nA hB nB p) • Formalism.FourierDecayAlt.D.orbIntegrand S γ1 F p) S.μSS := by
    intro θ hθ
    have h1 : Integrable ((fun q => θ q • Formalism.FourierDecayAlt.D.orbIntegrand S γ F q) ∘ Tp hA nA hB nB) S.μSS :=
      (hmp.integrable_comp_emb hemb).mpr hθ
    have h2 := (CinL S hA⁻¹ hB⁻¹).integrable_comp h1
    refine h2.congr ?_
    filter_upwards [hint θ] with p hp
    simp only [Function.comp]
    rw [← hp, CinL_inv S hhA hhB]
  have tr2 : ∀ θ : B.SS k r → ℝ, Integrable (fun p => θ p • Formalism.FourierDecayAlt.D.orbIntegrand S γ1 F p) S.μSS →
      Integrable (fun q => θ (Tq hA nA hB nB q) • Formalism.FourierDecayAlt.D.orbIntegrand S γ F q) S.μSS := by
    intro θ hθ
    refine (hmp.integrable_comp_emb hemb).mp ?_
    have h2 := (CinL S hA hB).integrable_comp hθ
    refine h2.congr ?_
    filter_upwards [hint (θ ∘ Tq hA nA hB nB)] with p hp
    simp only [Function.comp, Tq_Tp uA vA uB vB] at hp ⊢
    exact hp
  by_cases hE : CompleteSpace (Wq →L[ℂ] Wp)
  swap
  · unfold Formalism.FourierDecayAlt.D.orbJ
    split_ifs <;> simp only [integral_of_not_completeSpace hE, map_zero]
  unfold Formalism.FourierDecayAlt.D.orbJ
  by_cases h0 : ∃ θ, Formalism.FourierDecayAlt.D.IsNormCut S γ μR θ ∧
      Integrable (fun p => θ p • Formalism.FourierDecayAlt.D.orbIntegrand S γ F p) S.μSS
  · set θ0 := h0.choose with hθ0
    have hc0 := h0.choose_spec
    have hcut : Formalism.FourierDecayAlt.D.IsNormCut S γ1 (μR.map (conjA hA nA)) (θ0 ∘ Tp hA nA hB nB) :=
      cut_Tp S hhA hnA hhB hnB uγ hc0.1
    have hi1 := tr1 θ0 hc0.2
    have h1 : ∃ θ, Formalism.FourierDecayAlt.D.IsNormCut S γ1 (μR.map (conjA hA nA)) θ ∧
        Integrable (fun p => θ p • Formalism.FourierDecayAlt.D.orbIntegrand S γ1 F p) S.μSS := ⟨_, hcut, hi1⟩
    rw [dif_pos h1, dif_pos h0]
    rw [hInd F _ (θ0 ∘ Tp hA nA hB nB) h1.choose_spec.1 hcut h1.choose_spec.2 hi1]
    simp only [Function.comp]
    rw [← (CinL S hA hB).integral_comp_comm hi1]
    rw [integral_congr_ae (hint θ0)]
    exact hmp.integral_comp hemb (fun q => θ0 q • Formalism.FourierDecayAlt.D.orbIntegrand S γ F q)
  · have h1 : ¬ ∃ θ, Formalism.FourierDecayAlt.D.IsNormCut S γ1 (μR.map (conjA hA nA)) θ ∧
        Integrable (fun p => θ p • Formalism.FourierDecayAlt.D.orbIntegrand S γ1 F p) S.μSS := by
      rintro ⟨θ, hc, hi⟩
      exact h0 ⟨θ ∘ Tq hA nA hB nB, cut_Tq S hhA hnA hhB hnB uγ hc, tr2 θ hi⟩
    rw [dif_neg h1, dif_neg h0, map_zero]
end Formalism.FourierDecayAlt.P.Dx2.VV
