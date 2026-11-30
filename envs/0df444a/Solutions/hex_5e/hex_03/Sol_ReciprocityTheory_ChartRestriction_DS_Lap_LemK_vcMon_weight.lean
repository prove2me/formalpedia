-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vcMon_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:56:55.425235+00:00
-- url     : https://prove2.me/submissions/03704327-3220-491c-a454-cb630a7d2dc3

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_f4.hex_7f.Def_Lemmata_SmulListSum_SmulListSum
import Definitions.hex_20.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeA
import Theorems.hex_55.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vcHt_add
import Theorems.hex_1c.hex_d1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vcHt_zero
import Theorems.hex_cf.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vcHt_root
import Theorems.hex_0c.hex_96.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vc_inRootCone_zero__2f946919cb02
import Theorems.hex_89.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vc_inRootCone_add_root
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (T : Fin n → Fin n → Module.End ℂ U) (hT : IsGlRep T) {v : U}
    {base : Fin n → ℝ} (hv : ∀ a, T a a v = ((base a : ℝ) : ℂ) • v) :
    ∀ k, ∀ w ∈ vcMon T v k, ∃ ν : Fin n → ℝ, (∀ a, T a a w = ((ν a : ℝ) : ℂ) • w) ∧
      InRootCone (ν - base) ∧ (k : ℝ) ≤ vcHt (ν - base) := by
  have hz : ∀ w, w ∈ vcMon T v 0 → w = v := fun w hw => hw
  have hs : ∀ k w, w ∈ vcMon T v (k + 1) → ∃ a b, a < b ∧ ∃ x ∈ vcMon T v k, w = T a b x :=
    fun k w hw => hw
  intro k
  induction k with
  | zero =>
    intro w hw
    rw [hz w hw]
    refine ⟨base, hv, ?_, ?_⟩
    · rw [sub_self]
      exact vc_inRootCone_zero'
    · rw [sub_self, vcHt_zero]
      simp
  | succ k ih =>
    intro w hw
    obtain ⟨a, b, hab', x, hx, rfl⟩ := hs k w hw
    obtain ⟨ν, hxν, hcone, hht⟩ := ih x hx
    have hab : a ≠ b := ne_of_lt hab'
    have hw : ∀ c, T c c (T a b x) = (((ν + root a b) c : ℝ) : ℂ) • T a b x := by
      intro c
      have hc := LinearMap.congr_fun (hT c c a b) x
      have e : (T c c * T a b - T a b * T c c) x = T c c (T a b x) - T a b (T c c x) := by
        first
          | rfl
          | simp [LinearMap.sub_apply, Module.End.mul_apply]
          | simp [LinearMap.sub_apply, LinearMap.mul_apply]
      rw [e, hxν c, map_smul] at hc
      simp only [root, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      by_cases h1 : c = a
      · have h2 : ¬ b = c := by
          rw [h1]
          exact fun h => hab h.symm
        rw [if_pos h1, if_neg h2, sub_zero] at hc
        rw [h1] at hc ⊢
        rw [if_pos rfl, if_neg hab, sub_zero, Complex.ofReal_add, Complex.ofReal_one, add_smul,
          one_smul]
        rw [sub_eq_iff_eq_add] at hc
        rw [hc, add_comm]
      · by_cases h3 : c = b
        · have h2 : b = c := h3.symm
          rw [if_neg h1, if_pos h2, zero_sub] at hc
          rw [h3] at hc ⊢
          rw [if_neg (Ne.symm hab), if_pos rfl, zero_sub, ← sub_eq_add_neg, Complex.ofReal_sub,
            Complex.ofReal_one, sub_smul, one_smul]
          rw [LinearMap.neg_apply, sub_eq_iff_eq_add] at hc
          rw [hc, neg_add_eq_sub]
        · have h2 : ¬ b = c := fun h => h3 h.symm
          rw [if_neg h1, if_neg h2, sub_zero, LinearMap.zero_apply, sub_eq_zero] at hc
          rw [if_neg h1, if_neg h3, sub_zero, add_zero, hc]
    have e : ν + root a b - base = (ν - base) + root a b := by abel
    refine ⟨ν + root a b, hw, ?_, ?_⟩
    · rw [e]
      exact vc_inRootCone_add_root hcone hab'
    · rw [e, vcHt_add]
      have := vcHt_root hab'
      push_cast
      linarith
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
