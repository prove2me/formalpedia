-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.numStar_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:34:43.311888+00:00
-- url     : https://prove2.me/submissions/0e5a7358-8b5b-42d0-ab58-be6f021b82fa

import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Definitions.hex_12.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarNum
import Theorems.hex_15.hex_78.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_ev_log
import Theorems.hex_40.hex_8e.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_inv_delta1
import Theorems.hex_a2.hex_c9.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_Gp_le
import Theorems.hex_ce.hex_0a.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_first_count_le_log
import Theorems.hex_3f.hex_10.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_second_level_lt_good_of_log
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a1.hex_ee.Thm_Formalism_MainNotions_AuxBlock8_Pf_Nm_le_Sc
import Theorems.hex_9e.hex_1c.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_base
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fa.hex_99.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_w___le_5b39ce64b586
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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (eps : ℝ) (K : Consts) (hK : K.Nonneg) (C31 : ℝ) (hC31 : 0 < C31) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : D7) (L : SizeData₂ D), L.sc.x = x → L.sc.eps = eps → Formalism.MainNotions.SizesAt L →
      ParameterChoice' D L → ∀ bo : ℝ, SmallB D L K C31 bo → ∀ C : ℝ, CStar eps K C31 ≤ C → NumStar D L K C31 C bo := by
  by_cases heps : 0 < eps ∧ eps < 1 / 52
  swap
  · exact Filter.Eventually.of_forall fun x D L _ hLe =>
      absurd ⟨hLe ▸ L.sc.eps_pos, hLe ▸ L.sc.eps_lt⟩ heps
  obtain ⟨he0, he1⟩ := heps
  have E1 : ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ x := eventually_ge_atTop _
  have E2 := ev_log 514 (eps / 8) (by linarith)
  have E3 := ev_log (3 * cGE eps) (eps / 8) (by linarith)
  have E4 := ev_log (4 * C31) (1 - eps / 8) (by linarith)
  have E5 : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ≤ x := eventually_ge_atTop _
  filter_upwards [E1, E2, E3, E4, E5] with x h1 h2 h3 h4 h5
  intro D L hx hLe hS P bo hSB C hC
  subst hx
  subst hLe
  have hx0 : 0 < L.sc.x := sc_x_pos L.sc
  have hL : 1 ≤ Real.log L.sc.x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) h1
  have hy0 : 0 ≤ L.sc.x ^ (L.sc.eps / 8) := (Real.rpow_pos_of_pos hx0 _).le
  have hGp := Gp_le L.sc h1
  have hN1 := first_count_le_log L.sc h1
  obtain ⟨-, -, -, htII, -, -, -, -, htI1, -, -, -, -, hPr1, -⟩ := hK
  have hCS : CStar L.sc.eps K C31 ≤ C := hC
  unfold CStar at hCS
  have ha := mul_nonneg htII (Nat.cast_nonneg (α := ℝ) (rE L.sc.eps))
  have hb := mul_nonneg hPr1 hC31.le
  have hc := mul_nonneg htI1 (abs_nonneg (cNE L.sc.eps))
  obtain ⟨hw500, hcGw, hwb, hcG0, hScG⟩ := base P
  obtain ⟨-, hNmSc, -⟩ := Nm_le_Sc P
  have hn1 : 1 ≤ D.R.n := by
    have hexp : 0 ≤ 2 + 8 * L.sc.eps - Formalism.MainNotions.szTh L := by
      unfold Formalism.MainNotions.szTh
      linarith
    have h1n : (1 : ℝ) ≤ D.R.n := le_trans (Real.one_le_rpow L.sc.one_lt_alt.le hexp) hS.1.1
    exact_mod_cast h1n
  obtain ⟨hwx, -⟩ := w''_le L.sc D.R.n hn1
  have hb0 : 0 ≤ L.sc.b' := by linarith
  have hbx : L.sc.b' / L.sc.x ≤ L.sc.b' / 2 := div_le_div_of_nonneg_left hb0 (by norm_num) h5
  have hEta := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ht1 : (1 : ℝ) ≤ D.R.t := by exact_mod_cast D.R.t_odd.pos
  have heta0 : 0 ≤ L.etaSz := by linarith [hEta.1]
  have heta : L.etaSz ≤ L.sc.w'' D.R.n := by
    have h4e := hEta.2.2.2.1
    have hwx' : L.sc.w'' D.R.n / L.sc.x ≤ L.sc.w'' D.R.n :=
      div_le_self (by linarith) L.sc.one_lt_alt.le
    nlinarith
  have hNm : Nm D ≤ L.sc.w'' D.R.n := by
    unfold Nm
    linarith
  have hS4 : L.sc.w'' D.R.n + L.etaSz + cG L + Nm D ≤ 4 * (L.sc.b' / L.sc.x) := by linarith
  have hkey : 4 * C31 * Real.log L.sc.x * L.sc.x ^ (L.sc.eps / 8) ≤ L.sc.x := by
    calc 4 * C31 * Real.log L.sc.x * L.sc.x ^ (L.sc.eps / 8)
        ≤ L.sc.x ^ (1 - L.sc.eps / 8) * L.sc.x ^ (L.sc.eps / 8) :=
          mul_le_mul_of_nonneg_right h4 hy0
      _ = L.sc.x := by rw [← Real.rpow_add hx0]; simp
  have hinv := inv_delta1 L.sc
  have hrG : (rG L.sc : ℝ) = (rE L.sc.eps : ℝ) := rfl
  exact
    { hL2 := second_level_lt_good_of_log L hS h1 h2
      h3G := by
        push_cast
        calc (3 : ℝ) * (Gp L.sc : ℝ) ≤ 3 * (cGE L.sc.eps * Real.log L.sc.x * L.sc.x ^ (L.sc.eps / 8)) := by
              linarith
          _ = (3 * cGE L.sc.eps * Real.log L.sc.x) * L.sc.x ^ (L.sc.eps / 8) := by ring
          _ ≤ L.sc.x ^ (L.sc.eps / 8) * L.sc.x ^ (L.sc.eps / 8) := mul_le_mul_of_nonneg_right h3 hy0
          _ = L.sc.x ^ (L.sc.eps / 4) := by rw [← Real.rpow_add hx0]; ring_nf
      hlx := hL
      hGu := by
        have hpos : 0 ≤ C31 * Real.log L.sc.x * L.sc.x ^ (L.sc.eps / 8) :=
          mul_nonneg (mul_nonneg hC31.le (by linarith)) hy0
        calc C31 * Real.log L.sc.x / L.sc.delta1 * (L.sc.w'' D.R.n + L.etaSz + cG L + Nm D)
            = (C31 * Real.log L.sc.x * (1 / L.sc.delta1)) *
                (L.sc.w'' D.R.n + L.etaSz + cG L + Nm D) := by ring
          _ = (C31 * Real.log L.sc.x * L.sc.x ^ (L.sc.eps / 8)) *
                (L.sc.w'' D.R.n + L.etaSz + cG L + Nm D) := by rw [hinv]
          _ ≤ (C31 * Real.log L.sc.x * L.sc.x ^ (L.sc.eps / 8)) * (4 * (L.sc.b' / L.sc.x)) :=
              mul_le_mul_of_nonneg_left hS4 hpos
          _ = (4 * C31 * Real.log L.sc.x * L.sc.x ^ (L.sc.eps / 8)) * L.sc.b' / L.sc.x := by ring
          _ ≤ L.sc.x * L.sc.b' / L.sc.x := by gcongr
          _ = L.sc.b' := by field_simp
      hc0 := by
        unfold c0num
        linarith
      hkQ := hSB.1
      hDII := hSB.2.1
      hC3 := by linarith
      hCt := by rw [hrG]; linarith
      hCD := by linarith
      hCP := by linarith
      hN1 := by
        have hN1' : (N1 L.sc : ℝ) ≤ |cNE L.sc.eps| * Real.log L.sc.x :=
          hN1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
        calc K.kappaThresholdOne * (N1 L.sc : ℝ) ≤ K.kappaThresholdOne * (|cNE L.sc.eps| * Real.log L.sc.x) :=
              mul_le_mul_of_nonneg_left hN1' htI1
          _ = (K.kappaThresholdOne * |cNE L.sc.eps|) * Real.log L.sc.x := by ring
          _ ≤ C * Real.log L.sc.x := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      hbo := hSB.2.2 }
end Formalism.MainNotions.AuxBlock8.Pf.St
