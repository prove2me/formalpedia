-- Prove2me | solution 1 for Formalism.MainNotions.BridgeVolRatio.vol_ratio_of_gauge_volume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:41:31.267019+00:00
-- url     : https://prove2.me/submissions/9920b0b0-19b7-4f2a-a7c7-a7fac4d22cbb

import Definitions.hex_75.hex_b8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeDeepQ
import Definitions.hex_4f.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLevelGen
import Definitions.hex_95.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_NatSmulMulEq
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_f1.hex_4e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeVolRatio
import Theorems.hex_51.hex_93.Thm_Formalism_MainNotions_BridgeVolRatio_one_le_rd
import Theorems.hex_91.hex_9d.Thm_Formalism_MainNotions_BridgeVolRatio_one_le_f
import Theorems.hex_e2.hex_83.Thm_Formalism_MainNotions_BridgeVolRatio_kg_pos_fin
import Theorems.hex_e8.hex_27.Thm_Formalism_MainNotions_BridgeVolRatio_kg_sub
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d9.hex_35.Thm_Formalism_HermitianLatticeCounting_Final_CuspThresholdCounts_volLevel
import Theorems.hex_57.hex_da.Thm_Formalism_MainNotions_BridgeLevelGen_levelIdx
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeVolRatio
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.MainNotions.BridgeDeepQ
open scoped ENNReal TensorProduct
namespace Formalism.MainNotions.BridgeVolRatio
theorem _root_.solution (hGD : ∀ (n : ℕ) (ε : Fin n → Bool), Gauge.GaugeDens ε) {C0 : ℝ} (X : CData) {n₀ : ℕ} {A : ℝ}
    (hn₀ : 1 ≤ n₀) (hX : X.HypB n₀ A) (hV : GaugeVolumeBoundVar X C0) : VolRatio X (C0 + 2) := by
  obtain ⟨hset, hcount, -⟩ := hX
  have hH : X.μf.IsHaarMeasure := hcount.2.2.2.1
  have hn : 1 ≤ X.I.n := le_trans hn₀ hset.1
  have hb : (2 : ℝ) ≤ X.b := hset.2.2.1
  have hg : 1 ≤ X.g := hset.2.2.2.2.2.2.2.1
  obtain ⟨hpos, hfin⟩ := kg_pos_fin X hH hg
  have hKg_fin : X.μf (X.I.Kg X.g) < ∞ := lt_of_le_of_lt (measure_mono (kg_sub X.I X.g)) hfin
  have hK_pos : 0 < X.μf X.I.Kset := lt_of_lt_of_le hpos (measure_mono (kg_sub X.I X.g))
  set μK := (X.μf X.I.Kset).toReal with hμK
  set μKg := (X.μf (X.I.Kg X.g)).toReal with hμKg
  have hμK0 : 0 < μK := ENNReal.toReal_pos hK_pos.ne' hfin.ne
  have hμKg0 : 0 < μKg := ENNReal.toReal_pos hpos.ne' hKg_fin.ne
  have hU : 0 < X.I.gaugeU := Finset.prod_pos fun v _ => (hGD _ (X.I.ε v)).2

  have hidx : μK ≤ ((X.g : ℝ) ^ (2 * X.I.n ^ 2 * X.I.f)) * μKg := by
    have h := Formalism.MainNotions.BridgeLevelGen.levelIdx X.I X.μf hg
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hKg_fin.ne) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2
    simpa [hμK, hμKg] using h2
  have hvolK : (μKg / μK)⁻¹ ≤ (X.g : ℝ) ^ (2 * X.I.n ^ 2 * X.I.f) := by
    rw [inv_div, div_le_iff₀ hμKg0]; exact hidx
  have hlev := Formalism.HermitianLatticeCounting.Final.CuspThresholdCounts.volLevel C0 X.I.n X.I.f X.I.rd (X.g : ℝ) X.b
    (X.I.vol X.μf X.fund / (μK * X.I.gaugeU)) (μKg / μK) hn (one_le_f X.I) (one_le_rd X.I)
    (by exact_mod_cast hg) hb (div_pos hμKg0 hμK0) hV hvolK
  refine ⟨mul_pos hμKg0 hU, ?_⟩
  have e : X.I.vol X.μf X.fund / X.I.volKg X.μf X.g =
      X.I.vol X.μf X.fund / (μK * X.I.gaugeU) / (μKg / μK) := by
    unfold AutInst.volKg
    rw [← hμKg]
    field_simp
  rw [e]
  exact hlev
end Formalism.MainNotions.BridgeVolRatio
