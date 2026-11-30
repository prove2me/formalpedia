-- Prove2me | solution 1 for GlobalTheory.LeviIso.Chart.twist_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:51:44.758598+00:00
-- url     : https://prove2.me/submissions/88d341c4-ca68-4cb0-8959-351568d791bd

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_06.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalTriangular
import Definitions.hex_bf.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnBlocksSpanFlagOfBlockTriangularStatement
import Definitions.hex_d5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameOfIsotropicBlocksStatement
import Definitions.hex_8d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableUnitaryLeviBlockMapStatement
import Definitions.hex_fa.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjGaugeInvariant
import Definitions.hex_3b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingWithDensity
import Definitions.hex_fe.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarComplexGLMatricesConjAndSingularNull
import Definitions.hex_e8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemIsotropicFlagSelfAdjointLeviIffBlockStatement
import Definitions.hex_99.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocSizeBlocks
import Definitions.hex_17.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagStabilizerMulInvLeviComponentMemUnipotentStatement
import Definitions.hex_4e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviChartMapHaarCarriedInvariantStatement
import Definitions.hex_da.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsRadialMapUnitaryLeviBlockProductStatement
import Definitions.hex_cb.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureMatrixAlgebraSubgroupLocalAsymptoticStatement
import Definitions.hex_13.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebraIsotropicFlagSelfAdjointLevi
import Definitions.hex_e9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplementaryBlockUnitaryForms
import Theorems.hex_27.hex_ef.Thm_GlobalTheory_LeviIso_Chart_of_twist
import Theorems.hex_ad.hex_1d.Thm_GlobalTheory_LeviIso_Chart_tau_tau
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
noncomputable section
open GlobalTheory GlobalTheory.LeviIso GlobalTheory.LeviIso.Chart
variable {j : ℕ} {p : Matrix (Fin j) (Fin j) ℂ} {τ : ℂ →+* ℂ}
namespace GlobalTheory.LeviIso.Chart
theorem _root_.solution (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ) (hp : p.det ≠ 0) (y : Matrix (Fin j) (Fin j) ℂ) :
    ∃ x, Matrix.of (twist p τ x) = y := by
  refine ⟨fun r s => τ ((p⁻¹ * y * p) r s), ?_⟩
  have e : (Matrix.of fun r s => τ ((p⁻¹ * y * p) r s)).map τ = p⁻¹ * y * p := by
    ext r s
    simp only [Matrix.map_apply, Matrix.of_apply, tau_tau hτ]
  rw [of_twist, e]
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (Ne.isUnit hp), Matrix.mul_one,
    Matrix.mul_nonsing_inv_cancel_left _ _ (Ne.isUnit hp)]
end GlobalTheory.LeviIso.Chart
