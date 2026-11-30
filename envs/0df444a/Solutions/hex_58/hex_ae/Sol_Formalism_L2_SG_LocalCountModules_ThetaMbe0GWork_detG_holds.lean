-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.detG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:44:39.930434+00:00
-- url     : https://prove2.me/submissions/bae5e641-77a1-40fc-9103-4d00a32dddc8

import Definitions.hex_e7.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_Development
import Definitions.hex_d3.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_DetAddCor
import Theorems.hex_d8.hex_9e.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_det_add_cor
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution : DetG := by
  intro F _ _ _ E _ _ _ _ M g hs r Zh T T' hh hu
  let φ₁ : E →+* F := (RingHom.fst F F).comp g.e.toRingEquiv.toRingHom
  let φ₂ : E →+* F := (RingHom.snd F F).comp g.e.toRingEquiv.toRingHom
  have hφ₁ : ∀ x, φ₁ x = (g.e x).1 := fun _ => rfl
  have hφ₂ : ∀ x, φ₂ x = (g.e x).2 := fun _ => rfl
  have key : ∀ x : E, IsUnit x ↔ φ₁ x ≠ 0 ∧ φ₂ x ≠ 0 := by
    intro x
    rw [← isUnit_map_iff g.e x, Prod.isUnit_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
    rfl
  have hq : (g.q : F) ≠ 0 := by
    intro h
    exact g.q_irr.ne_zero (Subtype.ext h)
  set Zz := HermSp.ZZplusOf M Zh T T' with hZz
  have e1 : Zz.map φ₁ = (g.q : F)⁻¹ • Zh.map φ₁ + Matrix.of fun a b => cor r a b (T / (g.q : F)) := by
    ext a b
    rw [hZz]
    unfold HermSp.ZZplusOf
    rw [hs]
    by_cases h : a = Fin.last r ∧ b = Fin.last r
    · simp [hφ₁, cor, h, div_eq_inv_mul]
      try ring
    · simp [hφ₁, cor, h, div_eq_inv_mul]
  have e2 : Zz.map φ₂ = (-(g.q : F)⁻¹) • (Zh.map φ₂).transpose +
      Matrix.of fun a b => cor r a b (-(T' / (g.q : F))) := by
    ext a b
    rw [hZz]
    unfold HermSp.ZZplusOf
    rw [hs]
    by_cases h : a = Fin.last r ∧ b = Fin.last r
    · simp [hφ₂, cor, h, div_eq_inv_mul]
      try ring
    · simp [hφ₂, cor, h, div_eq_inv_mul]
  have hh1 : φ₁ ((Zh.submatrix Fin.castSucc Fin.castSucc).det) = 0 := by rw [hh, map_zero]
  have hh2 : φ₂ ((Zh.submatrix Fin.castSucc Fin.castSucc).det) = 0 := by rw [hh, map_zero]
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hh1 hh2
  obtain ⟨u1, u2⟩ := (key _).1 hu
  rw [RingHom.map_det, RingHom.mapMatrix_apply, e1, det_add_cor] at u1
  rw [RingHom.map_det, RingHom.mapMatrix_apply, e2, det_add_cor] at u2
  rw [key, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
  constructor
  · intro h0
    apply u1
    have hs1 : (((g.q : F)⁻¹ • Zh.map φ₁).submatrix Fin.castSucc Fin.castSucc) =
        (g.q : F)⁻¹ • ((Zh.submatrix Fin.castSucc Fin.castSucc).map φ₁) := by
      ext a b; simp
    rw [Matrix.det_smul, h0, hs1, Matrix.det_smul, hh1]
    ring
  · intro h0
    apply u2
    have hs2 : ((-(g.q : F)⁻¹) • (Zh.map φ₂).transpose).submatrix Fin.castSucc Fin.castSucc =
        (-(g.q : F)⁻¹) • ((Zh.submatrix Fin.castSucc Fin.castSucc).map φ₂).transpose := by
      ext a b; simp
    rw [Matrix.det_smul, Matrix.det_transpose, h0, hs2, Matrix.det_smul, Matrix.det_transpose, hh2]
    ring
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
