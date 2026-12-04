-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.orbitDerivCont_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:12:45.383451+00:00
-- url     : https://prove2.me/submissions/548cc391-4edc-4030-a545-41a729d29783

import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Theorems.hex_16.hex_16.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_words_cont
import Theorems.hex_e5.hex_0e.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_lie_conj
import Theorems.hex_e0.hex_10.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_foldr_conj
import Theorems.hex_80.hex_5d.Thm_Formalism_IndefR_SchurOrthogonalityAlt_gp_cont_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4e.hex_c4.Thm_Formalism_IndefR_SchurOrthogonalityAlt_conj_back_mem
import Theorems.hex_84.hex_84.Thm_Formalism_IndefR_SchurOrthogonalityAlt_rep_conj_back
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_45.hex_6e.Thm_PI_KFinSmoothW_Gard_umat_closedEmb
import Theorems.hex_e0.hex_14.Thm_PI_KFinSmoothW_Gard_umat_mul_inv
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution : OrbitDerivCont := by
  unfold OrbitDerivCont
  intro D V S M τ w hw l hl
  have : CompleteSpace (M.H τ) := (M.ds τ).1
  have hum : Continuous (PI.UpqRep.umat : PI.UpqRep.UJ (M.ε τ) → Matrix (Fin V.rank) (Fin V.rank) ℂ) :=
    (PI.KFinSmoothW.Gard.umat_closedEmb (M.ε τ)).continuous
  have hmul : ∀ h : PI.UpqRep.UJ (M.ε τ), ((M.fr τ)⁻¹ * PI.UpqRep.umat h * M.fr τ) *
      ((M.fr τ)⁻¹ * PI.UpqRep.umat h⁻¹ * M.fr τ) = 1 := by
    intro h
    calc ((M.fr τ)⁻¹ * PI.UpqRep.umat h * M.fr τ) * ((M.fr τ)⁻¹ * PI.UpqRep.umat h⁻¹ * M.fr τ)
        = (M.fr τ)⁻¹ * PI.UpqRep.umat h * (M.fr τ * (M.fr τ)⁻¹) * PI.UpqRep.umat h⁻¹ * M.fr τ := by
          simp only [Matrix.mul_assoc]
      _ = (M.fr τ)⁻¹ * (PI.UpqRep.umat h * PI.UpqRep.umat h⁻¹) * M.fr τ := by
          rw [fr_mul_inv]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [PI.KFinSmoothW.Gard.umat_mul_inv, Matrix.mul_one, fr_inv_mul]
  have e : (fun h : PI.UpqRep.UJ (M.ε τ) => l.foldr (dRep (M.rep τ)) (M.σ τ (PI.UpqRep.umat h) w)) =
      fun h => M.σ τ (PI.UpqRep.umat h)
        (((l.map fun X (h : PI.UpqRep.UJ (M.ε τ)) => ((M.fr τ)⁻¹ * PI.UpqRep.umat h⁻¹ * M.fr τ) * X *
          ((M.fr τ)⁻¹ * PI.UpqRep.umat h * M.fr τ)).map fun Y => Y h).foldr (dRep (M.rep τ)) w) := by
    funext h
    rw [← rep_conj_back M τ h, gp_foldr_conj M τ (conj_back_mem M τ h) (hmul h) l hl hw, List.map_map]
    rfl
  rw [e]
  refine gp_cont_apply M τ (gp_words_cont M τ _ ?_ ?_ w hw)
  · intro Y hY
    obtain ⟨X, -, rfl⟩ := List.mem_map.1 hY
    exact (((continuous_const.mul (hum.comp continuous_inv)).mul continuous_const).mul continuous_const).mul
      ((continuous_const.mul hum).mul continuous_const)
  · intro Y hY h
    obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hY
    exact gp_lie_conj (conj_back_mem M τ h) (hmul h) (hl X hX)
end Formalism.IndefR.SchurOrthogonalityAlt
