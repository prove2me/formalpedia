-- Prove2me | solution 1 for ConditionalKappaBounds.Rk.rank_admissible_of_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:24:00.514135+00:00
-- url     : https://prove2.me/submissions/bfbfe800-69bc-4e3e-a880-c5ae8d879916

import Mathlib
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3a.hex_5b.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_RkLemma
import Definitions.hex_fc.hex_ae.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_RkLemmaBridge
import Theorems.hex_3f.hex_6f.Thm_Formalism_BasicNotions_factRd
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
attribute [local simp] Formalism.H.dualEquiv_apply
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


section
namespace ConditionalKappaBounds.Rk
open Formalism.BasicNotions Formalism.MainNotions
private theorem rk_num (dp f m t : ℕ) (x Ct d rd CRd : ℝ) (hx : 1 < x) (hC : 6 ≤ CRd)
    (hdp : dp ≤ 2 * f * m) (hf : f ≤ t) (hm : m ≤ t) (ht1 : (1 : ℝ) ≤ t) (ht : (t : ℝ) ≤ x ^ Ct)
    (hd : x ^ (2 * Ct + 5) < d) (hrd : 2 * Real.sqrt d ≤ rd) : (dp : ℝ) ^ 2 ≤ rd ^ (CRd - 2) := by
  have hx0 : 0 < x := by linarith
  have h1 : (t : ℝ) ^ 2 ≤ d := by
    have a : (t : ℝ) ^ 2 ≤ (x ^ Ct) ^ 2 := pow_le_pow_left₀ (by linarith) ht 2
    have b : (x ^ Ct) ^ 2 = x ^ (2 * Ct) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
    have c : x ^ (2 * Ct) ≤ x ^ (2 * Ct + 5) := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    linarith
  have hd1 : 1 ≤ d := by nlinarith
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 hd1
  have hr1 : 1 ≤ rd := by linarith
  have h2 : 4 * d ≤ rd ^ 2 := by nlinarith
  have h3 : (dp : ℝ) ≤ 2 * (t : ℝ) ^ 2 := by
    have : dp ≤ 2 * t ^ 2 := hdp.trans (by
      have := Nat.mul_le_mul hf hm
      nlinarith)
    exact_mod_cast this
  have h4 : (dp : ℝ) ≤ rd ^ 2 := by linarith
  have h5 : (dp : ℝ) ^ 2 ≤ (rd ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h4 2
  have h6 : (rd ^ 2) ^ 2 = rd ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have h7 : rd ^ (4 : ℝ) ≤ rd ^ (CRd - 2) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  exact (h5.trans h6.le).trans h7
end ConditionalKappaBounds.Rk
end

set_option autoImplicit false
open ConditionalKappaBounds ConditionalKappaBounds.Rk
open Formalism.BasicNotions Formalism.MainNotions
namespace ConditionalKappaBounds.Rk
theorem _root_.solution (hc : RkProp) (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) {nch : NChoice D} (X : LiftErrorLocal.Loc D nch)
    (hT : DPle D X) (CRd : ℝ) (hC : 6 ≤ CRd) : ThetaNormsAndLinks.CharacterRankDiscriminant D X CRd := by
  intro d i Z y
  have hfk : D.R.f ≤ D.R.k := D.R.f_le_k
  have h5 := D.R.rank_add_five_le
  have h2m := D.R.two_le_m
  have hft : D.R.f ≤ D.R.t := by unfold Ranks.r at h5; omega
  have hmt : D.R.m ≤ D.R.t := by unfold Ranks.r at h5; have := D.R.m_add_three_le_k; omega
  have hrd : 2 * Real.sqrt (D.host.d : ℝ) ≤ D.host.rdE := by
    refine le_trans ?_ (factRd D.R D.host).1
    have he : 1 ≤ (D.R.e : ℝ) + 1 - (2 : ℝ) ^ (-(D.R.e : ℝ)) := by
      have : (2 : ℝ) ^ (-(D.R.e : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp)
      have : (2 : ℝ) ≤ D.R.e := by exact_mod_cast D.host.two_le_e
      linarith
    have h1 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((D.R.e : ℝ) + 1 - (2 : ℝ) ^ (-(D.R.e : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    rw [Real.rpow_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  exact rk_num _ D.R.f D.R.m D.R.t L.sc.x L.Ct D.host.d D.host.rdE CRd L.sc.one_lt_alt hC
    (hT d i Z y) hft hmt L.t_win.1 L.t_win.2 P.qd_pow.2 hrd
end ConditionalKappaBounds.Rk
