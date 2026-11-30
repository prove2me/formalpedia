-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.SplitF.split_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:33:31.154652+00:00
-- url     : https://prove2.me/submissions/0e8031a0-65a0-45c1-958c-2299fbbe42e3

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
import Theorems.hex_5c.hex_44.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_kl
import Theorems.hex_14.hex_f9.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_muN_cast
import Theorems.hex_f9.hex_c3.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_castM_castM
import Theorems.hex_c5.hex_f5.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_sf_muN
import Theorems.hex_8f.hex_12.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_rn_cont
import Theorems.hex_32.hex_10.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_embg_cont
import Theorems.hex_69.hex_4a.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_psi_meas
import Theorems.hex_27.hex_96.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_sf_RC
import Theorems.hex_cb.hex_23.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_phi_mp
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_f0.hex_4d.Thm_Formalism_FourierDecayAlt_P_Dx1_SN_castM_castM
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.SplitF
open Formalism.FourierDecayAlt.P.Dx2.Split Formalism.FourierDecayAlt.P.Dx2.SplitM Formalism.FourierDecayAlt.P.Dx2.MN
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.Dx2.SplitF
theorem _root_.solution (j : ℕ)
    (ih : ∀ ρ, D.muN k (j + ρ) =
      ((U.muRC k j ρ).prod ((volume : Measure (G.UT j → ℂ)).prod (D.muN k ρ))).map (Psi k j ρ)) (ρ : ℕ) :
    D.muN k ((j + 1) + ρ) =
      ((U.muRC k (j + 1) ρ).prod ((volume : Measure (G.UT (j + 1) → ℂ)).prod (D.muN k ρ))).map (Psi k (j + 1) ρ) := by
  haveI := sf_muN (k := k) ρ
  haveI := sf_muN (k := k) (j + ρ)
  haveI : SigmaFinite (volume : Measure (G.UT j → ℂ)) := by rw [MeasureTheory.volume_pi]; infer_instance
  haveI : SigmaFinite (U.muRC k j ρ) := sf_RC j ρ
  haveI : SigmaFinite (U.muRC k 1 (j + ρ)) := sf_RC 1 (j + ρ)
  haveI : SigmaFinite ((U.muRC k j ρ).prod ((volume : Measure (G.UT j → ℂ)).prod (D.muN k ρ))) := inferInstance
  rw [muN_cast (show (j + ρ) + 1 = (j + 1) + ρ by omega)]
  show (((U.muRC k 1 (j + ρ)).prod (D.muN k (j + ρ))).map
    (fun x => Matrix.of.symm (D.castM (Nat.add_comm 1 (j + ρ))
      (U.Rn k 1 (j + ρ) x.1 * U.embG k 1 (j + ρ) (Matrix.of x.2))))).map _ = _
  rw [ih ρ]
  have hΨ : Measurable (Psi k j ρ) := psi_meas j ρ
  have hF : Measurable (fun x : U.RC k 1 (j + ρ) × Mt k (j + ρ) => Matrix.of.symm (D.castM (Nat.add_comm 1 (j + ρ))
      (U.Rn k 1 (j + ρ) x.1 * U.embG k 1 (j + ρ) (Matrix.of x.2)))) := by
    have h1 : Continuous (fun x : U.RC k 1 (j + ρ) × Mt k (j + ρ) =>
        (Matrix.of.symm (U.Rn k 1 (j + ρ) x.1 * U.embG k 1 (j + ρ) (Matrix.of x.2)) : Mt k (1 + (j + ρ)))) :=
      ((rn_cont 1 (j + ρ)).comp continuous_fst).matrix_mul ((embg_cont 1 (j + ρ)).comp continuous_snd)
    exact ((castMt_cont (k := k) (Nat.add_comm 1 (j + ρ))).comp h1).measurable
  have hc : Measurable (castMt (k := k) (show (j + ρ) + 1 = (j + 1) + ρ by omega)) := (castMt_cont _).measurable
  have hp : (U.muRC k 1 (j + ρ)).prod
      (((U.muRC k j ρ).prod ((volume : Measure (G.UT j → ℂ)).prod (D.muN k ρ))).map (Psi k j ρ)) =
      ((U.muRC k 1 (j + ρ)).prod ((U.muRC k j ρ).prod ((volume : Measure (G.UT j → ℂ)).prod (D.muN k ρ)))).map
        (Prod.map id (Psi k j ρ)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hΨ, Measure.map_id]
  rw [hp, Measure.map_map hF (measurable_id.prodMap hΨ), Measure.map_map hc (hF.comp (measurable_id.prodMap hΨ))]
  have hfun : (castMt (k := k) (show (j + ρ) + 1 = (j + 1) + ρ by omega) ∘
      (fun x : U.RC k 1 (j + ρ) × Mt k (j + ρ) => Matrix.of.symm (D.castM (Nat.add_comm 1 (j + ρ))
        (U.Rn k 1 (j + ρ) x.1 * U.embG k 1 (j + ρ) (Matrix.of x.2)))) ∘ Prod.map id (Psi k j ρ)) =
      Psi k (j + 1) ρ ∘ Phi k j ρ := by
    funext z
    obtain ⟨x1, x, u, y⟩ := z
    simp only [Function.comp, Prod.map, id, castMt, Psi, Phi, Equiv.apply_symm_apply]
    rw [castM_castM]
    exact congrArg Matrix.of.symm (kl x1 x u (Matrix.of y))
  rw [hfun, ← Measure.map_map (psi_meas (j + 1) ρ) (phi_mp j ρ).measurable, (phi_mp j ρ).map_eq]
end Formalism.FourierDecayAlt.P.Dx2.SplitF
