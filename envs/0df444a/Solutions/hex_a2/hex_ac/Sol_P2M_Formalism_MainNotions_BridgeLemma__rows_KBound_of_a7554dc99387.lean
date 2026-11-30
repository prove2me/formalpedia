-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_KBound_of_a7554dc99387
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:48:01.061059+00:00
-- url     : https://prove2.me/submissions/c48f3543-0df2-4a15-8ff7-65f52528e082

import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDegF
import Definitions.hex_cc.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsKB
import Theorems.hex_27.hex_2a.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_bpow_le_HHZ_c253f0f2482d
import Theorems.hex_83.hex_de.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Dr_le_HHZ_a5b4462bf2dd
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c9.hex_dc.Thm_Formalism_HermitianLatticeCounting_Final_LatticeSumBounds_degFactorBound
import Theorems.hex_18.hex_da.Thm_Formalism_MainNotions_BridgeLemma_d_Gf_eq
import Theorems.hex_53.hex_73.Thm_Formalism_MainNotions_BridgeLemma_d_norm_Dmin
import Theorems.hex_e6.hex_ec.Thm_Formalism_MainNotions_BridgeLemma_d_rdE_pos
import Theorems.hex_e9.hex_b6.Thm_Formalism_MainNotions_BridgeLemma_d_two_le_b
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7e.hex_95.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_Gz_pos_632111dca2d9
import Theorems.hex_21.hex_b9.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_HH_term_b591875cfc70
import Theorems.hex_59.hex_a4.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_ch_sq_aee0d3a7c282
import Theorems.hex_82.hex_84.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_nu_eq_792fb3882516
import Theorems.hex_44.hex_01.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_sh_pos_7bbd353bf178
import Theorems.hex_6b.hex_b9.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Dr_zero_iff_df68f1f94101
import Theorems.hex_ad.hex_df.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_chRatio_eq_fba26ae3cdb4
import Theorems.hex_da.hex_cb.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_m_cast_b6714ea5d572
import Theorems.hex_23.hex_dc.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_HHZ_b7a3e2a78e25
import Theorems.hex_9a.hex_94.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_rpow_pow_7d3f75c3e74b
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {C' Cl Cg cb Cu cT CT C0 A c : ℝ} (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hHH : UnitaryVolumeMass.stHH D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c) (hc1 : 1 ≤ c) (hCT : CT ≤ c) : rows_KBound Y c := by
  intro t hG hrel
  have hrd := d_rdE_pos hH.1
  have hb := d_two_le_b D large₂
  have hb0 : 0 < large₂.sc.b := by linarith
  have hHH1 := rows_one_le_HHZ D large₂ (by linarith : 0 ≤ c) (termGramMatrix X t)
  by_cases hD : Dr (X.fl t) (X.fl' t) = 0
  · have e : rows_Kt Y t = 1 := by
      unfold rows_Kt
      refine Finset.prod_eq_one fun τ _ => ?_
      unfold chRatio
      rw [if_pos ((rows_Dr_zero_iff Y hrd t τ).2 hD)]
    rw [e, one_pow]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hHH1)
  · have eK : rows_Kt Y t = ∏ τ, (1 + Lat.ch (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ)) /
        Lat.sh (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ) := by
      unfold rows_Kt
      refine Finset.prod_congr rfl fun τ _ => ?_
      rw [rows_chRatio_eq Y hrd t τ]
      unfold onePlusChSh
      rw [if_neg hD]
    have hT1 : 1 ≤ Tr D u := by unfold Tr; exact_mod_cast (D.mem u).A.T_prime.pos
    have hT1' : 1 ≤ Tr D u' := by unfold Tr; exact_mod_cast (D.mem u').A.T_prime.pos
    have hDpos : ∀ τ, 0 < absDl D (termGramMatrix X t) D.R.rS τ := by
      intro τ
      rw [← d_norm_Dmin Y hrd t τ D.R.rS (Nat.le_succ _)]
      exact norm_pos_iff.2 fun h => hD ((rows_Dr_zero_iff Y hrd t τ).1 h)
    have hGeq : ∀ τ, Gz D (Tu D u) (Tu D u') (termGramMatrix X t) τ = Tr D u * Tr D u' * absDl D (termGramMatrix X t) D.R.rS τ ^ 2 *
        Lat.sh (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ) ^ 2 := by
      intro τ
      have h := rowsT_nu_eq Y hrd t hG hrel hD τ
      unfold nuV at h
      rw [d_Gf_eq Y hrd t τ, d_norm_Dmin Y hrd t τ D.R.rS (Nat.le_succ _)] at h
      have hne : Tr D u * absDl D (termGramMatrix X t) D.R.rS τ ^ 2 ≠ 0 := by
        have := hDpos τ
        positivity
      rw [div_eq_iff hne] at h
      rw [h]; ring
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h23, _, _⟩ := hH.1.1
    have hm2 : (2 : ℝ) ≤ D.R.m := by
      rw [rows_m_cast]; have : (0 : ℝ) ≤ D.R.rS := by positivity
      linarith
    have h6 : (Tr D u * Tr D u') ^ Fintype.card D.what₂.Tau ≤ HHZ D large₂.sc.b c (termGramMatrix X t) := by
      rw [D.what₂.card_Tau]
      have a1 : Tr D u * Tr D u' ≤ large₂.sc.b ^ (2 * (c * D.R.m)) := by
        have b1 : Tr D u ≤ large₂.sc.b ^ (c * (D.R.m : ℝ)) := (h23 u).2.trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by gcongr))
        have b2 : Tr D u' ≤ large₂.sc.b ^ (c * (D.R.m : ℝ)) := (h23 u').2.trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by gcongr))
        calc Tr D u * Tr D u' ≤ large₂.sc.b ^ (c * (D.R.m : ℝ)) * large₂.sc.b ^ (c * (D.R.m : ℝ)) :=
              mul_le_mul b1 b2 (by linarith) (by positivity)
          _ = _ := by rw [← Real.rpow_add hb0]; congr 1; ring
      calc (Tr D u * Tr D u') ^ D.R.f ≤ (large₂.sc.b ^ (2 * (c * D.R.m))) ^ D.R.f :=
            pow_le_pow_left₀ (by positivity) a1 _
        _ = large₂.sc.b ^ (2 * (c * D.R.m) * D.R.f) := rows_rpow_pow hb0 _ _
        _ ≤ _ := rows_bpow_le_HHZ D large₂ (by
            have h0 : 0 ≤ c * (D.R.m : ℝ) * D.R.f := by positivity
            have h1 : (2 : ℝ) ≤ c * (D.R.m : ℝ) ^ 2 := by nlinarith
            calc 2 * (c * (D.R.m : ℝ)) * D.R.f = (c * (D.R.m : ℝ) * D.R.f) * 2 := by ring
              _ ≤ (c * (D.R.m : ℝ) * D.R.f) * (c * (D.R.m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1 h0
              _ = _ := by ring) _
    have h8 : ∏ τ, max 1 (1 / Gz D (Tu D u) (Tu D u') (termGramMatrix X t) τ) ≤ HHZ D large₂.sc.b c (termGramMatrix X t) := by
      simp only [one_div]
      exact (rowsT_HH_term Y hH hHH t hG hrel).2.2.1
    have key := Formalism.HermitianLatticeCounting.Final.LatticeSumBounds.degFactorBound D.what₂.Tau
      (fun τ => Lat.sh (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ))
      (fun τ => Lat.ch (Tu D u) (Tu D u') (X.fl t) (X.fl' t) (embS D τ))
      (fun τ => Gz D (Tu D u) (Tu D u') (termGramMatrix X t) τ) (fun τ => absDl D (termGramMatrix X t) D.R.rS τ)
      (Tr D u) (Tr D u') (HHZ D large₂.sc.b c (termGramMatrix X t)) (one_le_mul_of_one_le_of_one_le hT1 hT1')
      (fun τ => ⟨rowsT_sh_pos Y hrd t hG hrel hD τ, by
        unfold Lat.ch; exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _), rowsT_ch_sq Y hrd t hG hrel hD τ⟩)
      (fun τ => rowsT_Gz_pos Y hrd t hG hrel τ) hDpos hGeq h6
      (rows_Dr_le_HHZ D large₂ hrd hH.2.1.1 hc1 _) h8
    rw [D.what₂.card_Tau] at key
    rw [eK]
    exact key
end Formalism.MainNotions.BridgeLemma₂
