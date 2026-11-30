-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.VV.rhoOfU_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:17:52.119759+00:00
-- url     : https://prove2.me/submissions/21423603-4cb5-4cec-b40c-8fcd6c34ee81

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
import Theorems.hex_60.hex_3e.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_conjN_out
import Theorems.hex_85.hex_36.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_rset_conj
import Theorems.hex_7b.hex_b3.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_uMap_conj
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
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
theorem _root_.solution (hz : C2.StdZ k r S.z) (hhA : hA ∈ UWset k r S.z) (hnA : nA ∈ Nset k r)
    (hhB : hB ∈ UWset k r S.z') (hnB : nB ∈ Nset k r)
    (hsfix : ∀ b, (hA * nA) *ᵥ fvec k r S.z b = fvec k r S.z b)
    {γ : B.Mat k r} (uγ : IsUnit γ.det)
    (hinj : Set.InjOn (C2.uMap k r S.z) (C6.Rset ((hA * nA)⁻¹ * γ * (hB * nB))))
    (u : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    Formalism.FourierDecayAlt.D.rhoOfU S ((hA * nA)⁻¹ * γ * (hB * nB)) u = (hA * nA)⁻¹ * Formalism.FourierDecayAlt.D.rhoOfU S γ u * (hA * nA) := by
  have uA := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_G hhA.1
  have vA := Formalism.FourierDecayAlt.P.Dx2.OrbJ.isUnit_of_N hnA
  have sA : IsUnit (hA * nA).det := by rw [Matrix.det_mul]; exact uA.mul vA
  unfold Formalism.FourierDecayAlt.D.rhoOfU
  by_cases h : ∃ ρ ∈ C6.Rset γ, C2.uMap k r S.z ρ = u
  · obtain ⟨h0m, h0u⟩ := h.choose_spec
    have hm1 := (rset_conj S hhA hnA hhB hnB uγ h.choose).mp h0m
    have hu1 : C2.uMap k r S.z ((hA * nA)⁻¹ * h.choose * (hA * nA)) = u := by
      rw [uMap_conj S hz sA hsfix h0m.1, h0u]
    have h1 : ∃ ρ ∈ C6.Rset ((hA * nA)⁻¹ * γ * (hB * nB)), C2.uMap k r S.z ρ = u := ⟨_, hm1, hu1⟩
    rw [dif_pos h1, dif_pos h]
    exact hinj h1.choose_spec.1 hm1 (by rw [h1.choose_spec.2, hu1])
  · have h1 : ¬ ∃ ρ ∈ C6.Rset ((hA * nA)⁻¹ * γ * (hB * nB)), C2.uMap k r S.z ρ = u := by
      rintro ⟨ρ1, hρ1, hu⟩
      apply h
      refine ⟨(hA * nA) * ρ1 * (hA * nA)⁻¹, ?_, ?_⟩
      · rw [rset_conj S hhA hnA hhB hnB uγ]
        have : (hA * nA)⁻¹ * ((hA * nA) * ρ1 * (hA * nA)⁻¹) * (hA * nA) = ρ1 := by
          have c : ∀ s : B.Mat k r, IsUnit s.det → s⁻¹ * (s * ρ1 * s⁻¹) * s = ρ1 := fun s hs => by
            simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hs, Matrix.mul_one,
              Matrix.nonsing_inv_mul_cancel_left _ _ hs]
          exact c _ sA
        rw [this]; exact hρ1
      · have hN : (hA * nA) * ρ1 * (hA * nA)⁻¹ ∈ Nset k r := conjN_out S.z_mem hhA hnA hρ1.1
        rw [← uMap_conj S hz sA hsfix hN]
        have : (hA * nA)⁻¹ * ((hA * nA) * ρ1 * (hA * nA)⁻¹) * (hA * nA) = ρ1 := by
          have c : ∀ s : B.Mat k r, IsUnit s.det → s⁻¹ * (s * ρ1 * s⁻¹) * s = ρ1 := fun s hs => by
            simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hs, Matrix.mul_one,
              Matrix.nonsing_inv_mul_cancel_left _ _ hs]
          exact c _ sA
        rw [this, hu]
    rw [dif_neg h1, dif_neg h, Matrix.mul_one, Matrix.nonsing_inv_mul _ sA]
end Formalism.FourierDecayAlt.P.Dx2.VV
