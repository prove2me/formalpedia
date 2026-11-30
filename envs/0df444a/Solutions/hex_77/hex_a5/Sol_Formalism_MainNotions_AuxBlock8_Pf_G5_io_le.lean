-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.io_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:45:31.568441+00:00
-- url     : https://prove2.me/submissions/b7cea51c-8def-43c2-a077-9535609166e1

import Definitions.hex_59.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
import Definitions.hex_2f.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_DfcHigh
import Theorems.hex_84.hex_67.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_dropI_nonneg
import Theorems.hex_74.hex_d6.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_mem_candF
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_cand_of_mem
import Theorems.hex_4d.hex_9e.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_lp_nonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ef.hex_4c.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_sv_le
import Theorems.hex_bf.hex_c9.Thm_Formalism_MainNotions_AuxBlock8_Pf_cand_of_VV_ne
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (X : Inst D L) (K : Consts) (hK : K.Nonneg) (P : ParameterChoice' D L) {a b : HH D → ℤ} (h : InWin L a b)
    (hSig : ∀ p, Cand D L K p → 0 ≤ Sig X K a b p) (p : ℕ) :
    Real.log p * ioP X K a b p ≤
      (if p ∈ candF D L K then Real.log p / p * (2 * dropI X K a b p + 4 * Sig X K a b p) else 0) *
        (((D.R.m : ℝ) * (D.host.TT.card : ℝ)) * L.sc.a) := by
  classical
  have ha := sc_one_lt_a L.sc
  unfold ioP
  split_ifs with hne hc hc
  · have hC := cand_of_mem hc
    have hp := hC.1
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hs := hSig p hC
    have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hsup : (VV X K a b p).sup' hne (fun t0 => Sv X K a b p t0) ≤
        2 * (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.a / p := by
      apply Finset.sup'_le
      intro t0 _
      refine le_trans (sv_le X K hK P h p hp hC.2.1 t0) ?_
      rw [div_le_div_iff_of_pos_right hp0]
      have hN : (Nv X p t0 : ℝ) ≤ (D.host.TT.card : ℝ) := by
        unfold Nv topsOn
        exact_mod_cast Finset.card_filter_le _ _
      have hm : (0 : ℝ) ≤ 2 * (D.R.m : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hN hm
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have h1 : 2 * Sig X K a b p * (VV X K a b p).sup' hne (fun t0 => Sv X K a b p t0) ≤
        2 * Sig X K a b p * (2 * (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.a / p) :=
      mul_le_mul_of_nonneg_left hsup (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 hl
    refine le_trans h2 ?_
    have hd := dropI_nonneg X K a b p
    have h3 : 0 ≤ Real.log p / p * dropI X K a b p * (((D.R.m : ℝ) * (D.host.TT.card : ℝ)) * L.sc.a) := by
      have := lp_nonneg p
      positivity
    have e : Real.log p * (2 * Sig X K a b p * (2 * (D.R.m : ℝ) * (D.host.TT.card : ℝ) * L.sc.a / p)) =
        Real.log p / p * Sig X K a b p * (4 * ((D.R.m : ℝ) * (D.host.TT.card : ℝ)) * L.sc.a) := by
      field_simp
      ring
    rw [e]
    linarith
  · exact absurd (mem_candF (cand_of_VV_ne X K a b p (Finset.nonempty_iff_ne_empty.1 hne))) hc
  · have hC := cand_of_mem hc
    have := hSig p hC
    have := dropI_nonneg X K a b p
    have := lp_nonneg p
    rw [mul_zero]
    positivity
  · simp
end Formalism.MainNotions.AuxBlock8.Pf.G5
