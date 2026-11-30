-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.prime_power_band_log_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:35:07.753738+00:00
-- url     : https://prove2.me/submissions/06ccb39b-8a72-4f4e-b6c7-47c753feaff0

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (X ρ P₀ : ℝ) (d : ℕ) (hd : 1 ≤ d) (hX : 1 ≤ X) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 3) (hP : 1 ≤ P₀)
    (S : Finset ℕ)
    (hS : ∀ p ∈ S, P₀ ≤ (p : ℝ) ∧ (p : ℝ) < X ∧ X * (1 - ρ) ≤ (p : ℝ) ^ d ∧ (p : ℝ) ^ d ≤ X * (1 + ρ)) :
    ∑ p ∈ S, Real.log p / p ≤ Real.log X * (3 * ρ + 1 / P₀) := by
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty]; positivity
  set a := S.min' hne with ha
  set b := S.max' hne with hb
  have haS : a ∈ S := S.min'_mem hne
  have hbS : b ∈ S := S.max'_mem hne
  have hab : a ≤ b := S.min'_le b hbS
  obtain ⟨a1, _, a3, _⟩ := hS a haS
  obtain ⟨_, _, _, b4⟩ := hS b hbS
  have ha0 : (0 : ℝ) < a := by linarith
  have hX0 : 0 < X := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ht1 : 1 ≤ (b : ℝ) / a := (one_le_div ha0).2 habR
  have ht : (b : ℝ) / a ≤ 1 + 3 * ρ := by
    calc (b : ℝ) / a ≤ ((b : ℝ) / a) ^ d := le_self_pow₀ ht1 (by omega)
      _ = (b : ℝ) ^ d / (a : ℝ) ^ d := div_pow _ _ _
      _ ≤ X * (1 + ρ) / (X * (1 - ρ)) := div_le_div₀ (by positivity) b4 (by positivity) a3
      _ = (1 + ρ) / (1 - ρ) := mul_div_mul_left _ _ hX0.ne'
      _ ≤ 1 + 3 * ρ := by
          rw [div_le_iff₀ h1ρ]
          nlinarith
  have hba : (b : ℝ) ≤ (1 + 3 * ρ) * a := (div_le_iff₀ ha0).1 ht
  have hcard : (S.card : ℝ) ≤ 3 * ρ * a + 1 := by
    have hsub : S ⊆ Finset.Icc a b := fun p hp => Finset.mem_Icc.2 ⟨S.min'_le p hp, S.le_max' p hp⟩
    have h1 : S.card ≤ b + 1 - a := by
      have := Finset.card_le_card hsub
      rwa [Nat.card_Icc] at this
    have h2 : (S.card : ℝ) ≤ (b : ℝ) + 1 - a := by
      have : S.card + a ≤ b + 1 := by omega
      have : (S.card : ℝ) + a ≤ b + 1 := by exact_mod_cast this
      linarith
    linarith
  have hterm : ∀ p ∈ S, Real.log p / p ≤ Real.log X / a := by
    intro p hp
    obtain ⟨p1, p2, _, _⟩ := hS p hp
    have hp0 : (0 : ℝ) < p := by linarith
    have hap : (a : ℝ) ≤ p := by exact_mod_cast S.min'_le p hp
    exact div_le_div₀ hlX (Real.log_le_log hp0 p2.le) ha0 hap
  calc ∑ p ∈ S, Real.log p / p ≤ ∑ _p ∈ S, Real.log X / a := Finset.sum_le_sum hterm
    _ = S.card * (Real.log X / a) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * ρ * a + 1) * (Real.log X / a) := by gcongr
    _ = Real.log X * (3 * ρ + 1 / a) := by field_simp
    _ ≤ Real.log X * (3 * ρ + 1 / P₀) := by gcongr
end Formalism.MainNotions.G.TopChoiceBounds
