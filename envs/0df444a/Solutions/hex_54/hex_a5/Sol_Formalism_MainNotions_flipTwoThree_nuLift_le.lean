-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.nuLift_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:25:34.43063+00:00
-- url     : https://prove2.me/submissions/8ab783be-339c-4fa5-8525-e5f86b2b73b2

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
import Theorems.hex_cc.hex_3c.Thm_Formalism_MainNotions_flipTwoThree_nums_basic
import Theorems.hex_74.hex_17.Thm_Formalism_MainNotions_flipTwoThree_nums_logs
import Theorems.hex_80.hex_e3.Thm_Formalism_MainNotions_flipTwoThree_wJ_mono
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {D : D7} {u : D.what₂.Word} {Cn x b L b' Sc eta : ℝ}
    (hN : Nums D (Tu D u) (D.host.g 0) (D.host.g 1) Cn x b L b' Sc eta) (hW : Wts D u Cn x b b' Sc eta)
    (τ : D.what₂.Tau) (i : ℕ) (hi : i < D.R.m) (a : Fin (D.R.N i)) :
    (nuLift D u τ i a : ℝ) ≤ (3 + Cn) * (x * b) := by
  classical
  obtain ⟨hL1, hCn, h4, hbb⟩ := nums_basic hN
  obtain ⟨-, -, -, h8, hScb, hetab⟩ := nums_logs hN
  have hx2 : 2 ≤ x := hN.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hb0 : 0 < b := hN.1
  have hSc : 1 ≤ Sc := hN.2.2.2.2.2.2.1
  have h2b : 2 * b ≤ x * b := mul_le_mul_of_nonneg_right hx2 hb0.le
  have hk := D.R.m_add_three_le_k
  have hw : (wJ D u τ i : ℝ) ≤ x * b := by
    by_cases ht : IsThick D τ
    · have := ((hW τ).2.2.2.2.2.1 ht i hi).2
      linarith
    · have := (hW τ).2.2.2.2.1 ht i hi
      linarith
  have hcol : ∀ c, c < D.R.k → (lamCol D u τ c : ℝ) ≤ (2 + Cn) * (x * b) := by
    intro c hc
    have hCxb : 0 ≤ Cn * (x * b) := by positivity
    by_cases ht : IsTop D τ
    · obtain ⟨-, t2, t3, -, t5⟩ := (hW τ).2.1 ht
      by_cases h0 : c = 0
      · subst h0; linarith
      by_cases h1 : c = D.R.k - 1
      · subst h1; linarith
      · have := (t5 c (by omega) (by omega)).2
        linarith
    · have h1 := ((hW τ).2.2.1 ht c hc).2
      have h2 : Cn * Sc ≤ Cn * (x * b) := mul_le_mul_of_nonneg_left (by linarith) hCn
      linarith
  have hlift : (lamLiftN D u τ a : ℝ) ≤ (2 + Cn) * (x * b) := by
    unfold lamLiftN
    split_ifs with hc
    · exact hcol _ hc
    · by_cases hj : ((a : ℕ) - D.R.k) / (D.R.t + 1) < D.R.m
      · have h1 := wJ_mono hW τ _ hj
        have h2 := (hW τ).2.2.2.2.2.2.1
        have h3 : -wJ D u τ (((a : ℕ) - D.R.k) / (D.R.t + 1)) ≤ lamCol D u τ (D.R.k - 1) := by linarith
        have h4 : ((-wJ D u τ (((a : ℕ) - D.R.k) / (D.R.t + 1)) : ℚ) : ℝ) ≤ (lamCol D u τ (D.R.k - 1) : ℝ) := by
          exact_mod_cast h3
        exact le_trans h4 (hcol _ (by omega))
      · have : wJ D u τ (((a : ℕ) - D.R.k) / (D.R.t + 1)) = 0 := by unfold wJ; rw [dif_neg hj]
        rw [this]; simp; positivity
  unfold nuLift
  push_cast
  linarith
end Formalism.MainNotions.flipTwoThree
