-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.rhsLim_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:54:59.752343+00:00
-- url     : https://prove2.me/submissions/479cb754-492b-463f-b4e2-e1d67e8bb1fb

import Mathlib
import Definitions.hex_8b.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHR
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_bc.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHRA
import Theorems.hex_d5.hex_d4.Thm_Formalism_L2_SG_Pf_BH_gVol_pos
import Theorems.hex_ee.hex_6a.Thm_Formalism_L2_SG_Pf_BH_rhs_bounds
import Theorems.hex_89.hex_0e.Thm_Formalism_L2_SG_Pf_BH_scale_lim
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cd.hex_83.Thm_Formalism_MainNotions_OnePlaceEstimates_GridOK_exists
import Theorems.hex_ea.hex_6e.Thm_Formalism_MainNotions_S_LargeEv_and
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bb.hex_24.Thm_Formalism_MainNotions_S_OwnEv_and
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
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Classical
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf.BH
theorem _root_.solution (hW : Sandwich) (hV : VolLim) : RhsLim := by
  intro k r μb hμb
  set L : ℝ := ((2 : ℝ) ^ r)⁻¹ with hLdef
  have hL : 0 < L := by positivity

  have hfin : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), rhs k r μb ((wBall k r ρ).indicator 1) ≠ ∞ := by
    obtain ⟨δ, hδ, hb⟩ := rhs_bounds hW k r μb hμb (ε := 1 / 2) (by norm_num) (by norm_num)
    have h := scale_lim hV k r μb hμb (a := 1 + 1 / 2) (by norm_num)
    have hpos := (tendsto_order.1 h).1 0 (by positivity)
    filter_upwards [hpos, self_mem_nhdsWithin, (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds]
      with ρ h1 h2 h3
    have hg := gVol_pos k r (s := ρ) h2
    have h4 : 0 < (Vol k r μb ((1 + 1 / 2) * ρ)).toReal := by
      by_contra hc
      replace hc := not_lt.1 hc
      have : (Vol k r μb ((1 + 1 / 2) * ρ)).toReal / gVol k r ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hg.le
      linarith
    exact ne_top_of_le_ne_top (ENNReal.toReal_pos_iff.1 h4).2.ne (hb ρ h2 h3).2
  rw [tendsto_order]
  constructor
  · intro a haL
    have hc : Tendsto (fun ε : ℝ => L * (1 - ε) ^ dG k r) (𝓝[>] 0) (𝓝 L) := by
      have : Continuous (fun ε : ℝ => L * (1 - ε) ^ dG k r) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, ⟨h1, h2⟩, h0⟩ :=
      (((tendsto_order.1 hc).1 a haL).and ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds)
        |>.and self_mem_nhdsWithin).exists
    obtain ⟨δ, hδ, hb⟩ := rhs_bounds hW k r μb hμb (ε := ε) h0 h2
    have h := scale_lim hV k r μb hμb (a := 1 - ε) (by linarith)
    have hlo := (tendsto_order.1 h).1 a (by simpa [mul_comm] using h1)
    filter_upwards [hlo, hfin, self_mem_nhdsWithin, (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds]
      with ρ h3 h4 h5 h6
    have hg := gVol_pos k r (s := ρ) h5
    refine lt_of_lt_of_le h3 (div_le_div_of_nonneg_right ?_ hg.le)
    exact ENNReal.toReal_mono h4 (hb ρ h5 h6).1
  · intro b hbL
    have hc : Tendsto (fun ε : ℝ => L * (1 + ε) ^ dG k r) (𝓝[>] 0) (𝓝 L) := by
      have : Continuous (fun ε : ℝ => L * (1 + ε) ^ dG k r) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, ⟨h1, h2⟩, h0⟩ :=
      (((tendsto_order.1 hc).2 b hbL).and ((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds)
        |>.and self_mem_nhdsWithin).exists
    obtain ⟨δ, hδ, hb⟩ := rhs_bounds hW k r μb hμb (ε := ε) h0 h2
    have h := scale_lim hV k r μb hμb (a := 1 + ε) (by linarith)
    have hup := (tendsto_order.1 h).2 b (by simpa [mul_comm] using h1)
    have hpos := (tendsto_order.1 h).1 0 (by positivity)
    filter_upwards [hup, hpos, self_mem_nhdsWithin, (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds]
      with ρ h3 h3' h5 h6
    have hg := gVol_pos k r (s := ρ) h5
    have h4 : 0 < (Vol k r μb ((1 + ε) * ρ)).toReal := by
      by_contra hc
      replace hc := not_lt.1 hc
      have : (Vol k r μb ((1 + ε) * ρ)).toReal / gVol k r ρ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hg.le
      linarith
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hg.le) h3
    exact ENNReal.toReal_mono (ENNReal.toReal_pos_iff.1 h4).2.ne (hb ρ h5 h6).2
end Formalism.L2.SG.Pf.BH
