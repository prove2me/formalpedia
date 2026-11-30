-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.Vand_lam_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:31:32.561594+00:00
-- url     : https://prove2.me/submissions/80f1af7d-167b-4ac6-b518-ccacbb351d25

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_b5.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaBoundOnBoundary
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (c : Sz.Cfg) (h : c.Ok) : 0 < Sz.Vand (c.k + c.m - 1) c.lam := by
  cases h with
  | mk hk hm hDel hv0 hv1 hb1 hgap =>
    have hv : ∀ i : ℕ, c.v i = c.vlast + 4 * c.Del * ((c.k : ℝ) - 1 - i) := by
      intro i
      simp only [Formalism.FourierDecayAlt.Sz.Cfg.v]
    have hb : ∀ a d : ℕ, 1 ≤ a → a + d ≤ c.m → c.b a + d ≤ c.b (a + d) := by
      intro a d ha hd
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := ih (by omega)
        have h2 := hgap (a + d) (by omega) (by omega)
        have e : a + (d + 1) = a + d + 1 := by omega
        rw [e]
        push_cast
        linarith
    have hD : (0 : ℝ) < c.Del := by linarith
    have hlam : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ c.k + c.m - 1 → c.lam j < c.lam i := by
      intro i j hi hij hj
      unfold Formalism.FourierDecayAlt.Sz.Cfg.lam
      by_cases hjk : j < c.k
      · have hik : i < c.k := by omega
        rw [if_pos hjk, if_pos hik, hv, hv]
        have hij' : (i : ℝ) < j := by exact_mod_cast hij
        have h4 : 0 < 4 * c.Del * ((j : ℝ) - i) := by
          apply mul_pos
          · linarith
          · linarith
        linarith
      · rw [if_neg hjk]
        by_cases hik : i < c.k
        · rw [if_pos hik, hv]
          have h1 := hb 1 (j + 1 - c.k - 1) le_rfl (by omega)
          have e : 1 + (j + 1 - c.k - 1) = j + 1 - c.k := by omega
          rw [e] at h1
          have h2 : (i : ℝ) ≤ c.k - 1 := by
            have h5 : ((i + 1 : ℕ) : ℝ) ≤ c.k := by exact_mod_cast (show i + 1 ≤ c.k by omega)
            push_cast at h5
            linarith
          have h3 : (0 : ℝ) ≤ ((j + 1 - c.k - 1 : ℕ) : ℝ) := by positivity
          have h4 : 0 ≤ 4 * c.Del * ((c.k : ℝ) - 1 - i) := by
            apply mul_nonneg
            · linarith
            · linarith
          linarith
        · rw [if_neg hik]
          have h1 := hb (i + 1 - c.k) (j - i) (by omega) (by omega)
          have e : i + 1 - c.k + (j - i) = j + 1 - c.k := by omega
          rw [e] at h1
          have h3 : (1 : ℝ) ≤ ((j - i : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - i by omega)
          linarith
    unfold Formalism.FourierDecayAlt.Sz.Vand
    apply Finset.prod_pos
    intro i hi
    apply Finset.prod_pos
    intro j hj
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_Ioc] at hj
    exact sub_pos.2 (hlam i j hi.1 hj.1 hj.2)
end Formalism.MainNotions.BridgeLemma
