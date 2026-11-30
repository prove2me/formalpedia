-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.sum_padicVal_window_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:04:24.809146+00:00
-- url     : https://prove2.me/submissions/51a6a28c-86d3-4613-a189-44b2bb493a0e

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq
import Definitions.hex_83.hex_57.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SumPadicValIntWindowLe
import Theorems.hex_90.hex_3c.Thm_Formalism_MainNotions_N_Ln17_sum_padicVal_window_split
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Classical Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution (l : ℕ) (hl : 2 ≤ l) (m S : ℕ) :
    ((∑ j ∈ range S, padicValNat l (m + 1 + j) : ℕ) : ℝ) ≤
      S / ((l : ℝ) - 1) + Real.logb l ((m + S : ℕ) : ℝ) := by
  have hl1 : (1:ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hlpos : (0:ℝ) < (l:ℝ) - 1 := by linarith
  rcases Nat.eq_zero_or_pos S with hS | hS
  · subst hS
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_div, zero_add, add_zero]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · simp [h0]
    · exact Real.logb_nonneg hl1 (by exact_mod_cast h0)
  obtain ⟨b, hb⟩ : ∃ b, b = Nat.log l (m + S) + 1 := ⟨_, rfl⟩
  have hlt : m + S < l ^ b := by rw [hb]; exact Nat.lt_pow_succ_log_self (by omega) _
  have E := sum_padicVal_window_split l hl m b S hlt
  have hT : ∑ i ∈ Ico 1 b, (m + S) / l ^ i ≤ ∑ i ∈ Ico 1 b, (m / l ^ i + (S / l ^ i + 1)) := by
    apply Finset.sum_le_sum
    intro i _
    have hq : 0 < l ^ i := by positivity
    rw [Nat.add_div hq]
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hT
  have hN : ∑ j ∈ range S, padicValNat l (m + 1 + j) ≤ ∑ i ∈ Ico 1 b, S / l ^ i + (b - 1) := by omega
  have hgeo : ((∑ i ∈ Ico 1 b, S / l ^ i : ℕ) : ℝ) ≤ S / ((l:ℝ) - 1) := by
    rw [Nat.cast_sum]
    calc ∑ i ∈ Ico 1 b, ((S / l ^ i : ℕ) : ℝ) ≤ ∑ i ∈ Ico 1 b, (S:ℝ) * (1 / (l:ℝ)) ^ i := by
          apply Finset.sum_le_sum
          intro i _
          rw [one_div, inv_pow, ← div_eq_mul_inv]
          calc ((S / l ^ i : ℕ) : ℝ) ≤ (S:ℝ) / ((l ^ i : ℕ) : ℝ) := Nat.cast_div_le
            _ = (S:ℝ) / (l:ℝ) ^ i := by push_cast; rfl
      _ = S * ∑ i ∈ Ico 1 b, (1 / (l:ℝ)) ^ i := by rw [Finset.mul_sum]
      _ ≤ S * ((1 / (l:ℝ)) ^ 1 / (1 - 1 / (l:ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply geom_sum_Ico_le_of_lt_one (by positivity)
          rw [div_lt_one (by linarith)]
          exact hl1
      _ = S / ((l:ℝ) - 1) := by
          have hl0 : (l:ℝ) ≠ 0 := by positivity
          have hl1' : (l:ℝ) - 1 ≠ 0 := hlpos.ne'
          rw [pow_one, one_sub_div hl0, div_div_div_cancel_right₀ hl0, one_div, div_eq_mul_inv]
  have hlog : ((b - 1 : ℕ) : ℝ) ≤ Real.logb l ((m + S : ℕ) : ℝ) := by
    have e : b - 1 = Nat.log l (m + S) := by omega
    rw [e, Real.le_logb_iff_rpow_le hl1 (by exact_mod_cast (show 0 < m + S by omega)), Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self l (show m + S ≠ 0 by omega)
  calc ((∑ j ∈ range S, padicValNat l (m + 1 + j) : ℕ) : ℝ)
      ≤ ((∑ i ∈ Ico 1 b, S / l ^ i + (b - 1) : ℕ) : ℝ) := by exact_mod_cast hN
    _ = ((∑ i ∈ Ico 1 b, S / l ^ i : ℕ) : ℝ) + ((b - 1 : ℕ) : ℝ) := by rw [Nat.cast_add]
    _ ≤ S / ((l:ℝ) - 1) + Real.logb l ((m + S : ℕ) : ℝ) := add_le_add hgeo hlog
end Formalism.MainNotions.N.Ln17
