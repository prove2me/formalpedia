-- Prove2me | solution 1 for Formalism.L2.DIV.flat_mem_lpFeasible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:39:18.061875+00:00
-- url     : https://prove2.me/submissions/25802fcc-2945-4d10-9e29-f91e8d6d3826

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP
import Theorems.hex_9d.hex_57.Thm_Formalism_L2_DIV_sum_zmod_sub_const
import Theorems.hex_5d.hex_0e.Thm_Formalism_L2_DIV_alt_sum_bounds
import Theorems.hex_4b.hex_f0.Thm_Formalism_L2_DIV_cycSum_rec
import Theorems.hex_9a.hex_66.Thm_Formalism_L2_DIV_cyc_den_pos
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
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
variable (l d : ℕ) [NeZero d] (Ds : ZMod d → ℝ)
namespace Formalism.L2.DIV
theorem _root_.solution (hl : 2 ≤ l) (hd : 2 ≤ d) (hD : ∀ s, 0 ≤ Ds s) (hflat : ∀ a b, Ds a ≤ (l : ℝ) * Ds b) :
    (∑ s, Ds s) / ((l : ℝ) + 1) ∈ lpFeasible l d Ds := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hi0 : 0 ≤ (l : ℝ)⁻¹ := by positivity
  set ρ : ℝ := 1 - (-1 : ℝ) ^ d * ((l : ℝ)⁻¹) ^ d with hρ
  have hρ0 : 0 < ρ := cyc_den_pos l d hl
  set x : ZMod d → ℝ := fun s => cycSum l d Ds d s / ρ with hx
  have hx0 : ∀ s, 0 ≤ x s := by
    intro s
    refine div_nonneg ?_ hρ0.le
    refine (alt_sum_bounds d (fun k => ((l : ℝ)⁻¹) ^ (k + 1) * Ds (s - (k : ZMod d)))
      (fun k => mul_nonneg (pow_nonneg hi0 _) (hD _)) (fun k => ?_)).1
    have h1 : (l : ℝ)⁻¹ * Ds (s - ((k + 1 : ℕ) : ZMod d)) ≤ Ds (s - (k : ZMod d)) := by
      rw [inv_mul_le_iff₀ hl0]
      exact hflat _ _
    calc ((l : ℝ)⁻¹) ^ (k + 1 + 1) * Ds (s - ((k + 1 : ℕ) : ZMod d))
        = ((l : ℝ)⁻¹) ^ (k + 1) * ((l : ℝ)⁻¹ * Ds (s - ((k + 1 : ℕ) : ZMod d))) := by ring
      _ ≤ ((l : ℝ)⁻¹) ^ (k + 1) * Ds (s - (k : ZMod d)) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hi0 _)
  have hrec : ∀ s, (l : ℝ) * x s + x (s - 1) = Ds s := by
    intro s
    have h := cycSum_rec l d Ds hl d s
    rw [ZMod.natCast_self, sub_zero] at h
    simp only [hx]
    rw [mul_div_assoc', ← add_div, h, div_eq_iff hρ0.ne', hρ]
    ring
  have htot : (∑ s, Ds s) / ((l : ℝ) + 1) = ∑ s, x s := by
    rw [div_eq_iff (by linarith)]
    have h1 : ∑ s, Ds s = ∑ s, ((l : ℝ) * x s + x (s - 1)) := Finset.sum_congr rfl fun s _ => (hrec s).symm
    rw [h1, Finset.sum_add_distrib, sum_zmod_sub_const d x 1, ← Finset.mul_sum]
    ring
  have hmem : 1 ∈ Finset.range d := Finset.mem_range.2 (by omega)
  refine ⟨fun s i => if i = 1 then x s else 0, ?_, ?_, ?_, ?_⟩
  · intro s i
    dsimp only
    split_ifs
    · exact hx0 s
    · exact le_rfl
  · rintro s i h
    dsimp only
    rw [if_neg]
    rintro rfl
    rcases h with h | h
    · exact h odd_one
    · omega
  · intro s
    have h1 : ∑ i ∈ Finset.range d, (l : ℝ) ^ i * (if i = 1 then x s else 0) = (l : ℝ) * x s := by
      rw [Finset.sum_eq_single 1 (fun i _ hi => by rw [if_neg hi, mul_zero]) (fun h => absurd hmem h)]
      simp
    have h2 : ∑ i ∈ Finset.range d, (if i = 1 then x (s - (i : ZMod d)) else 0) = x (s - 1) := by
      rw [Finset.sum_eq_single 1 (fun i _ hi => by rw [if_neg hi]) (fun h => absurd hmem h)]
      simp
    rw [h1, h2, hrec s]
  · rw [htot]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single 1 (fun i _ hi => if_neg hi) (fun h => absurd hmem h)]
    simp
end Formalism.L2.DIV
