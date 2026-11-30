-- Prove2me | solution 1 for Formalism.BasicNotions.RowWeightLemmas.nuRow_last_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:00:58.151753+00:00
-- url     : https://prove2.me/submissions/0cafb086-3eee-4281-9a6f-bc65c04e0ad8

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Theorems.hex_92.hex_65.Thm_Formalism_BasicNotions_RowWeightLemmas_nuRow_head
import Theorems.hex_97.hex_e6.Thm_Formalism_BasicNotions_RowWeightLemmas_nuRow_block
import Theorems.hex_bb.hex_48.Thm_Formalism_BasicNotions_RowWeightLemmas_e_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.RowWeightLemmas
namespace Formalism.BasicNotions.RowWeightLemmas
theorem _root_.solution (D : D7) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau) :
    0 < DV.nuRow D u (i + 1) τ (D.R.N i - 1) := by
  have hkpos : 0 < D.R.k := by have := D.R.m_add_three_le_k; omega
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    have hN : D.R.N 0 - 1 = D.R.k - 1 := by unfold Ranks.N; omega
    rw [hN, nuRow_head D u 0 hi τ (D.R.k - 1) (by omega)]
    have h1 := (D.hcW u τ).u_last_gt (by omega) (by omega)
    have h2 := (D.hcW u τ).gap_be ⟨0, by omega⟩
    have hrq : ((D.R.k - 1 : ℕ) : ℚ) = (D.R.k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have h3 : (0 : ℚ) < (D.hcW u τ).u ⟨D.R.k - 1, by omega⟩ + (D.hcW u τ).e ⟨0, hi⟩ -
        (2 * (D.R.N 0 : ℚ) + D.R.t - 2 * ((D.R.k - 1 : ℕ) : ℚ)) / 2 := by
      rw [hrq]
      unfold Ranks.N
      push_cast
      linarith
    exact_mod_cast h3
  · obtain ⟨q, rfl⟩ : ∃ q, i = q + 1 := ⟨i - 1, by omega⟩
    have hN : D.R.N (q + 1) - 1 = D.R.k + q * (D.R.t + 1) + D.R.t := by
      unfold Ranks.N; rw [Nat.add_mul]; omega
    rw [hN, nuRow_block D u (q + 1) hi τ q D.R.t (by omega) (by omega)]
    have h1 := e_step (D.hcW u τ) q hi
    have h3 : (0 : ℚ) < (D.hcW u τ).e ⟨q + 1, hi⟩ - (D.hcW u τ).e ⟨q, by omega⟩ -
        (((q + 1 : ℕ) : ℚ) - (q : ℚ)) * ((D.R.t : ℚ) + 1) := by
      push_cast
      linarith
    exact_mod_cast h3
end Formalism.BasicNotions.RowWeightLemmas
