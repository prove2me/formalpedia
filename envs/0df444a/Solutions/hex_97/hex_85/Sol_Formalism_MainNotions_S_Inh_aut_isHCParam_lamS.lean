-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.aut_isHCParam_lamS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:12:40.532168+00:00
-- url     : https://prove2.me/submissions/062d18ce-eaed-49c5-bc37-21187c1ec7af

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Theorems.hex_95.hex_b3.Thm_Formalism_MainNotions_S_Inh_aut_strictAnti_of_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open MeasureTheory NumberField Matrix Finset IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S
open scoped TensorProduct InnerProductSpace ComplexOrder
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (R : Ranks) (P : HCParam R) : Formalism.QuantumDeterminants.IsHCParam (lamS R P) := by
  have hk : R.m + 3 ≤ R.k := R.m_add_three_le_k
  have hm : 2 ≤ R.m := R.two_le_m
  have hr : R.r = R.k + R.m - 1 := rfl
  have hv : ∀ (j : ℕ) (hj : j < R.k - 1) (x : Fin R.r), x.val = j → lamS R P x = (P.v ⟨j, hj⟩ : ℝ) := by
    intro j hj x hx
    subst hx
    simp only [lamS, dif_pos hj]
  have hb : ∀ (j : ℕ) (hj : j < R.m) (x : Fin R.r), x.val = R.k - 1 + j → lamS R P x = -(P.b ⟨j, hj⟩ : ℝ) := by
    intro j hj x hx
    have h1 : ¬ x.val < R.k - 1 := by omega
    have h2 : x.val - (R.k - 1) < R.m := by omega
    have e : (⟨x.val - (R.k - 1), h2⟩ : Fin R.m) = ⟨j, hj⟩ := Fin.ext (show x.val - (R.k - 1) = j by omega)
    simp only [lamS, dif_neg h1, dif_pos h2, e]
  refine ⟨aut_strictAnti_of_step _ ?_, ?_⟩
  · intro i hi
    have hir : i.val + 1 < R.k + R.m - 1 := hr ▸ hi
    rcases lt_trichotomy (i.val + 1) (R.k - 1) with h1 | h1 | h1
    · rw [hv (i.val + 1) h1 ⟨i.val + 1, hi⟩ rfl, hv i.val (by omega) i rfl]
      have a1 := P.u_gt_v ⟨i.val + 1, h1⟩
      have a2 := P.v_gt_u ⟨i.val, by omega⟩
      exact_mod_cast a1.trans a2
    · rw [hb 0 (by omega) ⟨i.val + 1, hi⟩ (show i.val + 1 = R.k - 1 + 0 by omega), hv i.val (by omega) i rfl]
      have a1 := P.u_last_gt (by omega) (by omega)
      have a2 := P.v_gt_u ⟨i.val, by omega⟩
      have e : (⟨R.k - 1, by omega⟩ : Fin R.k) = ⟨i.val + 1, by omega⟩ := Fin.ext (show R.k - 1 = i.val + 1 by omega)
      rw [e] at a1
      exact_mod_cast a1.trans a2
    · have hj : i.val - (R.k - 1) + 1 < R.m := by omega
      have hj' : i.val - (R.k - 1) < R.m := by omega
      rw [hb (i.val - (R.k - 1) + 1) hj ⟨i.val + 1, hi⟩ (show i.val + 1 = R.k - 1 + (i.val - (R.k - 1) + 1) by omega),
        hb (i.val - (R.k - 1)) hj' i (by omega)]
      have a1 := P.gap_be ⟨i.val - (R.k - 1), hj'⟩
      have a2 := P.gap_eb ⟨i.val - (R.k - 1), hj'⟩ hj
      have ht : (0 : ℚ) < ((R.t : ℚ) + 3) / 2 := by positivity
      have a3 : P.b ⟨i.val - (R.k - 1), hj'⟩ < P.b ⟨i.val - (R.k - 1) + 1, hj⟩ := by linarith
      have a4 : (P.b ⟨i.val - (R.k - 1), hj'⟩ : ℝ) < P.b ⟨i.val - (R.k - 1) + 1, hj⟩ := by exact_mod_cast a3
      linarith
  · intro a
    have ha : a.val < R.k + R.m - 1 := hr ▸ a.isLt
    obtain ⟨K2, hK⟩ := R.k_even
    obtain ⟨M2, hM⟩ := R.m_even
    have hrr : ((R.r : ℕ) : ℝ) = (K2 : ℝ) + K2 + M2 + M2 - 1 := by
      have h1 : R.r + 1 = K2 + K2 + M2 + M2 := by omega
      have h2 : ((R.r : ℕ) : ℝ) + 1 = (K2 : ℝ) + K2 + M2 + M2 := by exact_mod_cast h1
      linarith
    rw [hrr]
    by_cases h1 : a.val < R.k - 1
    · obtain ⟨z, hz⟩ := P.v_int ⟨a.val, h1⟩
      refine ⟨z - K2 - M2 + 1, ?_⟩
      rw [hv a.val h1 a rfl, hz]
      push_cast
      ring
    · have h2 : a.val - (R.k - 1) < R.m := by omega
      obtain ⟨z, hz⟩ := P.b_int ⟨a.val - (R.k - 1), h2⟩
      refine ⟨-z - K2 - M2 + 1, ?_⟩
      rw [hb (a.val - (R.k - 1)) h2 a (by omega), hz]
      push_cast
      ring
end Formalism.MainNotions.S.Inh
