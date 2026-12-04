-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.zetaNormExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:06:23.174906+00:00
-- url     : https://prove2.me/submissions/0d285e7f-443a-4170-a65c-5e7dfe5c4d06

import Definitions.hex_4f.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableOfDecay4
import Definitions.hex_33.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingDecay
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Definitions.hex_df.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellInversePair
import Definitions.hex_5a.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormEqRadialFormOne
import Theorems.hex_61.hex_7f.Thm_Formalism_FourierDecayAlt_P_PBF_measurable_zetaM
import Theorems.hex_63.hex_3a.Thm_Formalism_FourierDecayAlt_P_PBF_rbP_map_zeta
import Theorems.hex_f4.hex_25.Thm_Formalism_FourierDecayAlt_P_PBF_haar_smul
import Theorems.hex_36.hex_d9.Thm_Formalism_FourierDecayAlt_P_B2x3_compactW
import Theorems.hex_2f.hex_c3.Thm_Formalism_FourierDecayAlt_P_B2x3_haarW
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_12.hex_7a.Thm_Formalism_FourierDecayAlt_P_JCx2_measurable_radial_weight
import Theorems.hex_39.hex_e4.Thm_Formalism_FourierDecayAlt_P_JCx2_rb_map
import Theorems.hex_cc.hex_c0.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_haar_smul
import Theorems.hex_cc.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_z_mem
import Theorems.hex_08.hex_bb.Thm_Formalism_FourierDecayAlt_P_MAx3_F_z_mem
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_37.hex_69.Thm_Formalism_FourierDecayAlt_P_PBH_glev_last_eq
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_8c.hex_75.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_haar_finite
import Theorems.hex_2b.hex_e0.Thm_Formalism_FourierDecayAlt_P_SettingConstruction_haar_smul
import Theorems.hex_31.hex_82.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Asm_haar_finite
import Theorems.hex_eb.hex_a1.Thm_Formalism_FourierDecayAlt_P_opposite_weyl_haar_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.JCx2
open scoped ENNReal NNReal Matrix
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution : Formalism.FourierDecayAlt.P.PBO.ZetaNormExists := by
  intro k r Wp Wq _ _ _ _ Bs
  obtain ⟨μb, hb⟩ := Formalism.FourierDecayAlt.P.opposite_weyl_haar_exists k r
  obtain ⟨C, hC, hmap⟩ := rb_map Bs.k_pos Bs.z_mem Bs.z'_mem Bs.T_pos Bs.T'_pos Bs.sec hb Bs.haarW Bs.haarW'
  have hfW : IsFiniteMeasure Bs.μW := RankOneEmbeddings.R1.haar_finite B2x3.compactW Bs.z_mem Bs.T_pos Bs.haarW
  have hfW' : IsFiniteMeasure Bs.μW' := RankOneEmbeddings.R1.haar_finite B2x3.compactW Bs.z'_mem Bs.T'_pos Bs.haarW'
  set a : ℝ≥0∞ := (C : ℝ≥0∞) * (Bs.μW Set.univ * Bs.μW' Set.univ) with ha
  have ha0 : a ≠ 0 := by
    refine (ENNReal.mul_pos (by exact_mod_cast hC.ne') (ENNReal.mul_pos ?_ ?_).ne').ne'
    · exact Measure.measure_univ_ne_zero.2 Bs.haarW.ne_zero
    · exact Measure.measure_univ_ne_zero.2 Bs.haarW'.ne_zero
  have haT : a ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
  have hlaw : μb.map (fun g : Mt k r => Q.zetaL k r Bs.z Bs.z' (Fin.last r) (Matrix.of g)) =
      a • (volume : Measure ℂ).withDensity (rbW k (Tz k r Bs.z) (Tz k r Bs.z')) := by
    rw [hmap, Measure.map_smul, rbP_map_zeta, smul_smul]
  refine ⟨a⁻¹ • μb, ?_, fun ψ hψ => ?_⟩
  · rw [Formalism.FourierDecayAlt.P.PBH.glev_last_eq]
    exact haar_smul hb (ENNReal.inv_ne_zero.2 haT) (ENNReal.inv_ne_top.2 ha0)
  · rw [lintegral_smul_measure, ← lintegral_map hψ (measurable_zetaM Bs), hlaw, lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_radial_weight k _ _) hψ, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel ha0 haT, one_mul]
    rfl
end Formalism.FourierDecayAlt.P.PBF
