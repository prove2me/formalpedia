-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nd_fill_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:13:15.484923+00:00
-- url     : https://prove2.me/submissions/e30036e6-568d-4932-8779-35b69ce4e153

import Definitions.hex_68.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdLszLe
import Definitions.hex_1e.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdBNonneg
import Theorems.hex_27.hex_e8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_x_ge
import Theorems.hex_f2.hex_1e.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_nd_b__nonneg_6e3082cd7a74
import Theorems.hex_7b.hex_ea.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_nd_b__le_b0d27c2a0ff9
import Theorems.hex_4a.hex_1d.Thm_P2M_Formalism_MainNotions_FormalGroupSystem_Pf_nd_w___le_c71086b4fcd8
import Theorems.hex_b3.hex_35.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_eta_le
import Theorems.hex_15.hex_fb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_bT_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (X : Formalism.MainNotions.G.Inst D L) (hS : Formalism.MainNotions.SizesAt L) (j : ℕ) (hj : 1 ≤ j) (t : Formalism.MainNotions.G.HH D) :
    Formalism.MainNotions.G.fillG X (Formalism.MainNotions.G.bL L) j (false, t) ≤ 4 * L.sc.a := by
  have hx : (1 : ℝ) ≤ L.sc.x := nd_x_ge
  have hb'a : L.sc.b' ≤ L.sc.a := nd_b'_le
  have hb'0 : 0 ≤ L.sc.b' := nd_b'_nonneg
  have heta : L.etaSz ≤ L.sc.a := nd_eta_le hS
  have hw : L.sc.w'' D.R.n ≤ L.sc.b' := nd_w''_le
  have hka : 0 ≤ Formalism.MainNotions.G.kaJ D j := by
    unfold Formalism.MainNotions.G.kaJ
    have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have h2 : (0 : ℝ) ≤ (D.R.t : ℝ) := by positivity
    have h3 : (0 : ℝ) ≤ (D.R.k : ℝ) := by positivity
    apply div_nonneg _ (by norm_num)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (j : ℝ) - 1) (by linarith : (0 : ℝ) ≤ (D.R.t : ℝ) + 1)]
  unfold Formalism.MainNotions.G.fillG Formalism.MainNotions.G.fill
  dsimp only
  split_ifs with hc
  · have ht : t ∈ D.host.TT := hc.2
    have htop : Formalism.MainNotions.G.IsTopPl D (false, t) := by
      unfold Formalism.MainNotions.G.IsTopPl
      exact ⟨rfl, ht⟩
    have ho := (X.off_top j (false, t) htop).2
    have hbl : ((Formalism.MainNotions.G.bL L t : ℤ) : ℝ) ≤ 5 / 4 * L.sc.a := by
      unfold Formalism.MainNotions.G.bL
      rw [dif_pos ht]
      exact nd_bT_le hS ⟨t, ht⟩
    have hbx : L.sc.b' / L.sc.x ≤ L.sc.b' := div_le_self hb'0 hx
    linarith
  · have hthin : Formalism.MainNotions.G.IsThinPl D (false, t) := by
      unfold Formalism.MainNotions.G.IsThinPl Formalism.MainNotions.G.IsTopPl Formalism.MainNotions.G.IsThickPl
      dsimp only
      exact ⟨fun h => hc ⟨rfl, h.2⟩, fun h => Bool.false_ne_true h.1⟩
    have ho := (X.off_thin j (false, t) hthin).2
    linarith
end Formalism.MainNotions.FormalGroupSystem.Pf
