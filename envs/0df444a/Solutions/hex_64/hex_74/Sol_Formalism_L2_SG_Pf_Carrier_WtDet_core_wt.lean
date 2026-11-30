-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.WtDet.core_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:36:01.906154+00:00
-- url     : https://prove2.me/submissions/87fb1f1e-434b-4e81-b0f7-e28fb50fb384

import Mathlib
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_a7.hex_dc.Def_Formalism_HermitianCurvature_StatementC
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_16.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormLeadMinorOne
import Theorems.hex_d2.hex_17.Thm_Formalism_L2_SG_Pf_Carrier_WtDet_norm_det_ptMat
import Theorems.hex_26.hex_d6.Thm_Formalism_L2_SG_Pf_Carrier_WtDet_norm_leadMinor_one
import Theorems.hex_bf.hex_53.Thm_Formalism_L2_SG_Pf_Carrier_WtDet_leadMinor_big
import Theorems.hex_c7.hex_fb.Thm_Formalism_L2_SG_Pf_Carrier_WtDet_FA_append
import Theorems.hex_d2.hex_1d.Thm_Formalism_L2_SG_Pf_Carrier_WtDet_FH_append
import Theorems.hex_aa.hex_b8.Thm_Formalism_L2_SG_Pf_Carrier_WtDet_FA_pre
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.WtDet
variable {N : ℕ}
namespace Formalism.L2.SG.Pf.Carrier.WtDet
theorem _root_.solution (k r : ℕ) (hk : 1 ≤ k) (T T' : ℝ) (q : Formalism.MainNotions.S.Point ℂ (r + 1)) (L1 : List (ℂ × ℕ)) (c : ℂ) (s : ℕ)
    (h : q.1 = L1 ++ [(c, s)]) (GG : ℝ) (hGG : s = 1 → GG = ‖c‖ ^ 2 - T * T') :
    Formalism.MainNotions.S.ThB.Gpt T T' q ^ (k - 1) * FH r 1 q.1 = FA k r GG 1 q.1 := by
  have hsum : (L1.map Prod.snd).sum + s = r + 1 := by
    have := q.2.2
    rw [h] at this
    simpa using this
  have hpos1 : ∀ x ∈ L1, 1 ≤ x.2 := fun x hx => (q.2.1 x (by rw [h]; exact List.mem_append_left _ hx)).2
  have hs : 1 ≤ s := (q.2.1 (c, s) (by rw [h]; simp)).2
  have hFA : FA k r GG 1 q.1 = FH r 1 L1 * (L1.map fun x => ‖x.1‖ ^ x.2).prod ^ (2 * (k - 1)) *
      FA k r GG (1 + (L1.map Prod.snd).sum) [(c, s)] := by
    rw [h, FA_append, FA_pre k r hk GG L1 1 le_rfl (by omega) hpos1]
  have hFH : FH r 1 q.1 = FH r 1 L1 * FH r (1 + (L1.map Prod.snd).sum) [(c, s)] := by rw [h, FH_append]
  have hD : ‖(Formalism.MainNotions.S.ptMat q).det‖ = (L1.map fun x => ‖x.1‖ ^ x.2).prod * ‖c‖ ^ s := by
    rw [norm_det_ptMat, h, List.map_append, List.prod_append]
    simp
  have hfull : Formalism.MainNotions.S.leadMinor (Formalism.MainNotions.S.ptMat q) (r + 1) le_rfl = (Formalism.MainNotions.S.ptMat q).det := by
    have hid : (Fin.castLE (le_refl (r + 1))) = id := funext fun a => Fin.ext rfl
    simp only [Formalism.MainNotions.S.leadMinor, hid, Matrix.submatrix_id_id]
  have hr0 : r + 1 - (1 + (L1.map Prod.snd).sum + s - 1) = 0 := by omega
  have hlast : 1 + (L1.map Prod.snd).sum + s - 1 = r + 1 := by omega
  simp only [Formalism.MainNotions.S.ThB.Gpt, hfull, Complex.normSq_eq_norm_sq, hD]
  rw [hFA, hFH]
  rcases Nat.lt_or_ge s 2 with hs2 | hs2
  · have hs1 : s = 1 := by omega
    subst hs1
    have hFA1 : FA k r GG (1 + (L1.map Prod.snd).sum) [(c, 1)] = (‖c‖ ^ 2 - T * T') ^ (k - 1) := by
      simp only [FA]
      rw [if_pos (by refine ⟨hlast, ?_⟩; trivial), hGG rfl, mul_one]
    have hFH1 : FH r (1 + (L1.map Prod.snd).sum) [(c, 1)] = 1 := by
      simp only [FH]
      rw [hr0]
      simp
    rw [hFA1, hFH1, norm_leadMinor_one q L1 c h]
    have hb : ((L1.map fun x => ‖x.1‖ ^ x.2).prod * ‖c‖ ^ 1) ^ 2 - T * T' * (L1.map fun x => ‖x.1‖ ^ x.2).prod ^ 2 =
        (L1.map fun x => ‖x.1‖ ^ x.2).prod ^ 2 * (‖c‖ ^ 2 - T * T') := by ring
    rw [hb, mul_pow, ← pow_mul]
    ring
  · rw [leadMinor_big q L1 c s hs2 h]
    have hx : ‖c‖ ^ (2 * (s : ℤ) * (Formalism.FourierDecayAlt.C.Mlev k r (r + 1) + s - 3)) =
        ‖c‖ ^ (2 * s * (2 * 0 + s - 1)) * (‖c‖ ^ s) ^ (2 * (k - 1)) := by
      rw [← pow_mul, ← pow_add, ← zpow_natCast]
      congr 1
      have h2 : 1 ≤ 2 * 0 + s := by omega
      simp only [Formalism.FourierDecayAlt.C.Mlev]
      zify [h2, hk]
      push_cast
      ring
    have hFA2 : FA k r GG (1 + (L1.map Prod.snd).sum) [(c, s)] =
        ‖c‖ ^ (2 * s * (2 * 0 + s - 1)) * (‖c‖ ^ s) ^ (2 * (k - 1)) := by
      simp only [FA]
      rw [if_neg (by omega), hlast, hx, mul_one]
    have hFH2 : FH r (1 + (L1.map Prod.snd).sum) [(c, s)] = ‖c‖ ^ (2 * s * (2 * 0 + s - 1)) := by
      simp only [FH]
      rw [hr0, mul_one]
    rw [hFA2, hFH2]
    simp only [norm_zero]
    ring
end Formalism.L2.SG.Pf.Carrier.WtDet
