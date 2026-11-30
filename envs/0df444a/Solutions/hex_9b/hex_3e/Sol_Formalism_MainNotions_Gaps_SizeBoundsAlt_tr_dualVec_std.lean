-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.tr_dualVec_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:58:13.523552+00:00
-- url     : https://prove2.me/submissions/858aa686-af22-41a8-ae2d-09636a7381a2

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_54.hex_65.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_tr_dual_nonempty
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (hT : PI.TransferenceMinima) {N : ℕ} (hN : 1 ≤ N)
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin N)))
    (hs : Submodule.span ℝ (M : Set (EuclideanSpace ℝ (Fin N))) = ⊤) (Λ : ℝ) (hΛ : 0 < Λ)
    (hL : ∀ x ∈ M, x ≠ 0 → Λ ≤ ‖x‖) (B : ℝ) (hB : (N : ℝ) / Λ < B) :
    ∃ v : Fin N → EuclideanSpace ℝ (Fin N), (∀ j, v j ∈ PI.dualZ M) ∧ LinearIndependent ℝ v ∧
      ∀ j, ‖v j‖ ≤ B := by
  have hd : DiscreteTopology M := by
    apply discreteTopology_of_isOpen_singleton_zero
    rw [Metric.isOpen_singleton_iff]
    refine ⟨Λ, hΛ, fun y hy => ?_⟩
    by_contra hne
    have h1 : (y : EuclideanSpace ℝ (Fin N)) ≠ 0 := fun h => hne (Subtype.ext h)
    have h2 := hL y y.2 h1
    rw [dist_zero_right] at hy
    exact absurd hy (not_lt.mpr h2)
  have hmain := hT N M hd hs 1 le_rfl hN
  rw [Nat.add_sub_cancel] at hmain

  have hex : ∃ x ∈ M, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : (M : Set (EuclideanSpace ℝ (Fin N))) ⊆ {0} := fun x hx => hcon x hx
    have h1 : Submodule.span ℝ (M : Set (EuclideanSpace ℝ (Fin N))) ≤ ⊥ := by
      rw [Submodule.span_le]; intro x hx; simpa using h0 hx
    rw [hs] at h1
    have h2 : finrank ℝ (EuclideanSpace ℝ (Fin N)) = 0 := by
      have : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) = ⊥ := le_bot_iff.mp h1
      rw [← finrank_top, this, finrank_bot]
    simp at h2
    omega
  have hlow : Λ ≤ PI.succMin M 1 := by
    unfold PI.succMin
    apply le_csInf
    · obtain ⟨x, hx, hx0⟩ := hex
      exact ⟨‖x‖, norm_nonneg _, fun _ => x, fun _ => hx, by
        rw [linearIndependent_unique_iff]; exact hx0, fun _ => le_rfl⟩
    · rintro t ⟨_, v, hv, hli, hvt⟩
      exact (hL _ (hv 0) (hli.ne_zero 0)).trans (hvt 0)
  have hnn : 0 ≤ PI.succMin (PI.dualZ M) N := by
    unfold PI.succMin
    exact Real.sInf_nonneg (fun t ht => ht.1)
  have hle : PI.succMin (PI.dualZ M) N ≤ (N : ℝ) / Λ := by
    rw [le_div_iff₀ hΛ]
    calc PI.succMin (PI.dualZ M) N * Λ ≤ PI.succMin (PI.dualZ M) N * PI.succMin M 1 :=
          mul_le_mul_of_nonneg_left hlow hnn
      _ = PI.succMin M 1 * PI.succMin (PI.dualZ M) N := mul_comm _ _
      _ ≤ N := hmain
  have hlt : PI.succMin (PI.dualZ M) N < B := lt_of_le_of_lt hle hB
  obtain ⟨v0, hv0, hli0⟩ := tr_dual_nonempty M hd hs
  unfold PI.succMin at hlt
  have hne : {t : ℝ | 0 ≤ t ∧ ∃ v : Fin N → EuclideanSpace ℝ (Fin N),
      (∀ j, v j ∈ PI.dualZ M) ∧ LinearIndependent ℝ v ∧ ∀ j, ‖v j‖ ≤ t}.Nonempty :=
    ⟨∑ j, ‖v0 j‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), v0, hv0, hli0, fun j =>
      Finset.single_le_sum (f := fun j => ‖v0 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)⟩
  obtain ⟨t, ⟨_, v, hv, hli, hvt⟩, htB⟩ := exists_lt_of_csInf_lt hne hlt
  exact ⟨v, hv, hli, fun j => (hvt j).trans htB.le⟩
end Formalism.MainNotions.Gaps.SizeBoundsAlt
