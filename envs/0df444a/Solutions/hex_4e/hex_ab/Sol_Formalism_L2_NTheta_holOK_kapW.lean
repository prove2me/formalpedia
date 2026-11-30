-- Prove2me | solution 1 for Formalism.L2.NTheta.holOK_kapW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:04:29.244064+00:00
-- url     : https://prove2.me/submissions/a507a430-2305-4ab5-a970-2df2cdb6acde

import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_62.hex_87.Def_Formalism_LocalToGlobal_HeckeThetaElements_DefsWt
import Theorems.hex_9d.hex_a9.Thm_Formalism_L2_NTheta_lamAt_add_add_le
import Theorems.hex_ea.hex_2f.Thm_Formalism_L2_NTheta_kapW_cast
import Theorems.hex_ea.hex_29.Thm_Formalism_L2_NTheta_holEnt_kapW
import Theorems.hex_c3.hex_9b.Thm_Formalism_L2_NTheta_odd_r
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.NTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.NTheta
theorem _root_.solution {R : Ranks} (h : HCParam R) (p q : ℕ) (hpq : p + q = R.r) : HolOK p q (kapW h p q) := by
  have hodd : Odd (p + q) := by
    rw [hpq]
    exact odd_r R
  refine ⟨fun i i' hii => ?_, fun c c' hcc => ?_, fun i c => ?_⟩
  · have hq : ((kapW h p q (Sum.inl i') : ℤ) : ℚ) ≤ ((kapW h p q (Sum.inl i) : ℤ) : ℚ) := by
      rw [kapW_cast h p q hodd, kapW_cast h p q hodd]
      simp only [kapQ, Sum.elim_inl]
      have hle : (i : ℕ) ≤ (i' : ℕ) := hii
      have hi' := i'.isLt
      have hm := lamAt_add_add_le h ((i' : ℕ) - i) i (by omega)
      have e : (i : ℕ) + ((i' : ℕ) - i) = i' := by omega
      rw [e] at hm
      have hc : (((i' : ℕ) - i : ℕ) : ℚ) = ((i' : ℕ) : ℚ) - ((i : ℕ) : ℚ) := by
        rw [Nat.cast_sub hle]
      rw [hc] at hm
      linarith
    exact_mod_cast hq
  · have hq : ((kapW h p q (Sum.inr c') : ℤ) : ℚ) ≤ ((kapW h p q (Sum.inr c) : ℤ) : ℚ) := by
      rw [kapW_cast h p q hodd, kapW_cast h p q hodd]
      simp only [kapQ, Sum.elim_inr]
      have hle : (c : ℕ) ≤ (c' : ℕ) := hcc
      have hc' := c'.isLt
      have hm := lamAt_add_add_le h ((c' : ℕ) - c) (p + c) (by omega)
      have e : p + (c : ℕ) + ((c' : ℕ) - c) = p + c' := by omega
      rw [e] at hm
      have hc : (((c' : ℕ) - c : ℕ) : ℚ) = ((c' : ℕ) : ℚ) - ((c : ℕ) : ℚ) := by
        rw [Nat.cast_sub hle]
      rw [hc] at hm
      linarith
    exact_mod_cast hq
  · rw [holEnt_kapW h p q hodd, holEnt_kapW h p q hodd]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hi := i.isLt
    have hc := c.isLt
    have hm := lamAt_add_add_le h (p + (c : ℕ) - i) i (by omega)
    have e : (i : ℕ) + (p + (c : ℕ) - i) = p + c := by omega
    rw [e] at hm
    have hd : (1 : ℚ) ≤ ((p + (c : ℕ) - i : ℕ) : ℚ) := by
      have h1 : 1 ≤ p + (c : ℕ) - i := by omega
      exact_mod_cast h1
    linarith
end Formalism.L2.NTheta
