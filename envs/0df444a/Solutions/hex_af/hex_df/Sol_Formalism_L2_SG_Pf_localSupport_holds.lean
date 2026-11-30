-- Prove2me | solution 1 for Formalism.L2.SG.Pf.localSupport_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:33:42.250569+00:00
-- url     : https://prove2.me/submissions/29da202f-cdbc-4e5e-9358-09a1ccda1670

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
import Theorems.hex_69.hex_50.Thm_Formalism_L2_SG_Pf_modK_mul_unit
import Theorems.hex_1d.hex_06.Thm_Formalism_L2_SG_Pf_det_assoc_pts
import Theorems.hex_9b.hex_54.Thm_Formalism_L2_SG_Pf_det_amat
import Theorems.hex_78.hex_73.Thm_Formalism_L2_SG_Pf_last_one
import Theorems.hex_fb.hex_da.Thm_Formalism_L2_SG_Pf_ptMat_last
import Theorems.hex_c1.hex_81.Thm_Formalism_L2_SG_Pf_dmin_snoc
import Theorems.hex_3a.hex_af.Thm_Formalism_L2_SG_Pf_amat_last
import Theorems.hex_2d.hex_4f.Thm_Formalism_L2_SG_Pf_zeta_snoc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Matrix NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators
namespace Formalism.L2.SG.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.L2.SG.SupportG.SupportLoc D := by
  intro δ M p _hA T T' w w' hk hK
  have hl : locK M δ T T' p (D.R.rS + 1) w w' ≠ 0 := by
    intro h0
    apply hK
    unfold KtopP
    rw [h0, mul_zero, zero_mul]
  unfold locK at hl
  split at hl
  · rename_i a b ha hb
    obtain ⟨haU, u, hdet⟩ := det_assoc_pts (M p) a b hl
    have ea := det_amat δ T T' p w a ha
    have eb := det_amat δ T T' p w' b hb
    by_cases h0 : Dmin w D.R.rS = 0
    · have h0' : Dmin w' D.R.rS = 0 := by
        unfold kind at hk
        rw [if_pos h0] at hk
        by_contra hne
        rw [if_neg hne] at hk
        exact absurd hk (by simp)
      rw [h0, map_zero, mul_zero, mul_zero, add_zero] at ea
      rw [h0', map_zero, mul_zero, mul_zero, add_zero] at eb
      have hL : IsUnit ((∏ x : Fin (D.R.rS + 1), rho δ p x) ^ 2 * kap p ^ (D.R.rS + 1)) :=
        isUnit_of_mul_isUnit_left (ea ▸ haU)
      have hX : (D.s.atP p).ιE (Dmin w' (D.R.rS + 1)) =
          (D.s.atP p).ιE (Dmin w (D.R.rS + 1)) * (((u : (M p).R)) : (D.s.atP p).Ep) := by
        apply hL.mul_left_cancel
        rw [← eb, hdet, ea]
        ring
      refine ⟨?_, by rw [h0, h0']⟩
      rw [hX, modK_mul_unit]
    · have h0' : Dmin w' D.R.rS ≠ 0 := by
        unfold kind at hk
        rw [if_neg h0] at hk
        intro hne
        rw [if_pos hne] at hk
        exact absurd hk (by simp)
      have hz : zetaOf w = zetaOf w' := by
        unfold kind at hk
        rw [if_neg h0, if_neg h0'] at hk
        exact Option.some.inj hk
      obtain ⟨l0, t, hb0, hs0⟩ := last_one w h0
      obtain ⟨l0', t', hb0', hs0'⟩ := last_one w' h0'
      have htt : t' = t := by
        rw [← zeta_snoc w h0 l0 t hb0 hs0, ← zeta_snoc w' h0' l0' t' hb0' hs0', hz]
      subst htt
      have hL1 : (∏ x : Fin (D.R.rS + 1), rho δ p x) ^ 2 * kap p ^ (D.R.rS + 1) =
          ((∏ x : Fin D.R.rS, rho δ p x) ^ 2 * kap p ^ D.R.rS) * (rho δ p D.R.rS * rho δ p D.R.rS * kap p) := by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        ring
      rw [amat_last δ T T' p w a ha l0 t' hb0 hs0, ptMat_last w l0 t' hb0 hs0, dmin_snoc w l0 t' hb0 hs0, hL1,
        map_mul] at ea
      rw [amat_last δ T T' p w' b hb l0' t' hb0' hs0', ptMat_last w' l0' t' hb0' hs0', dmin_snoc w' l0' t' hb0' hs0',
        hL1, map_mul] at eb
      have ea' : a.mat.det = (((∏ x : Fin D.R.rS, rho δ p x) ^ 2 * kap p ^ D.R.rS) * blkTop δ T T' p (D.R.rS + 1) 1 t') *
          (D.s.atP p).ιE (Dmin w D.R.rS) := by rw [ea]; ring
      have eb' : b.mat.det = (((∏ x : Fin D.R.rS, rho δ p x) ^ 2 * kap p ^ D.R.rS) * blkTop δ T T' p (D.R.rS + 1) 1 t') *
          (D.s.atP p).ιE (Dmin w' D.R.rS) := by rw [eb]; ring
      have hL : IsUnit (((∏ x : Fin D.R.rS, rho δ p x) ^ 2 * kap p ^ D.R.rS) * blkTop δ T T' p (D.R.rS + 1) 1 t') :=
        isUnit_of_mul_isUnit_left (ea' ▸ haU)
      have hY : (D.s.atP p).ιE (Dmin w' D.R.rS) =
          (D.s.atP p).ιE (Dmin w D.R.rS) * (((u : (M p).R)) : (D.s.atP p).Ep) := by
        apply hL.mul_left_cancel
        rw [← eb', hdet, ea']
        ring
      refine ⟨?_, by rw [hY, modK_mul_unit]⟩
      rw [dmin_snoc w l0 t' hb0 hs0, dmin_snoc w' l0' t' hb0' hs0', map_mul, map_mul, hY]
      rw [show (D.s.atP p).ιE (Dmin w D.R.rS) * (((u : (M p).R)) : (D.s.atP p).Ep) * (D.s.atP p).ιE t' =
        (D.s.atP p).ιE (Dmin w D.R.rS) * (D.s.atP p).ιE t' * (((u : (M p).R)) : (D.s.atP p).Ep) by ring,
        modK_mul_unit]
  · exact absurd rfl hl
end Formalism.L2.SG.Pf
