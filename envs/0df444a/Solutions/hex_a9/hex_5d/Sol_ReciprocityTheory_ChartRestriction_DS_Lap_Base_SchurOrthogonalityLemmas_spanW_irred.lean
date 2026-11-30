-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas.spanW_irred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:33:15.88217+00:00
-- url     : https://prove2.me/submissions/91725a1f-ac4b-4af7-8490-b35ab1ca6fcb

import Definitions.hex_77.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_EqSmulHighestWeightOfIsWeight
import Definitions.hex_28.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RootSumApply
import Theorems.hex_33.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_SchurOrthogonalityLemmas_wt_full
import Theorems.hex_71.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_SchurOrthogonalityLemmas_w_wtK
import Theorems.hex_20.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_SchurOrthogonalityLemmas_rhoK_adj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5a.hex_31.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_SchurOrthogonalityLemmas_eq_smul_highestWeight_of_isWeight
import Theorems.hex_af.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_SchurOrthogonalityLemmas_spanW_le
import Theorems.hex_3c.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_SchurOrthogonalityLemmas_w_mem_spanW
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
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas
open ReciprocityTheory.ChartRestriction.DS
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {Λ : Fin (2 * r + k + 1) → ℝ} (T : S7.KType ε Λ)
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas
theorem _root_.solution (hε : ∀ a : Fin (2 * r + k + 1), a.val < k → ε a = true) (S' : Submodule ℂ T.V)
    (hle : S' ≤ spanW (k := k) (r := r) T)
    (hS' : ∀ h ∈ Matrix.unitaryGroup (Fin k) ℂ, ∀ v ∈ S', rhoK (k := k) (r := r) T h v ∈ S') :
    S' = ⊥ ∨ spanW (k := k) (r := r) T ≤ S' := by
  have hperp : ∀ h ∈ Matrix.unitaryGroup (Fin k) ℂ, ∀ v ∈ S'ᗮ, rhoK (k := k) (r := r) T h v ∈ S'ᗮ := by
    intro h hh v hv
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro u hu
    rw [rhoK_adj T hε hh]
    exact hv _ (hS' _ (Unitary.star_mem hh) u hu)
  have hbot : ∀ x, x ∈ S' → x ∈ S'ᗮ → x = 0 := by
    intro x h1 h2
    have hm : x ∈ S' ⊓ S'ᗮ := ⟨h1, h2⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hm
    exact (Submodule.mem_bot ℂ).1 hm
  obtain ⟨p, hp, q, hq, hpq⟩ := S'.exists_add_mem_mem_orthogonal T.w
  have hpw : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset (Formalism.MainNotions.S.allPos k)) (rhoK (k := k) (r := r) T)
      (fun q => Λ (fI k r q)) p := by
    intro t ht
    have hu : dgk t ∈ Matrix.unitaryGroup (Fin k) ℂ := ht.1
    have h1 := w_wtK T t ht
    set c := Complex.exp (((∑ a, Λ (fI k r a) * t a : ℝ) : ℂ) * Complex.I)
    change rhoK (k := k) (r := r) T (dgk t) T.w = c • T.w at h1
    change rhoK (k := k) (r := r) T (dgk t) p = c • p
    rw [hpq, map_add, smul_add] at h1
    have hA : rhoK (k := k) (r := r) T (dgk t) p - c • p ∈ S' := S'.sub_mem (hS' _ hu _ hp) (S'.smul_mem _ hp)
    have hB : rhoK (k := k) (r := r) T (dgk t) p - c • p ∈ S'ᗮ := by
      have e : rhoK (k := k) (r := r) T (dgk t) p - c • p = c • q - rhoK (k := k) (r := r) T (dgk t) q := by
        rw [sub_eq_sub_iff_add_eq_add, h1]
        exact add_comm _ _
      rw [e]
      exact S'ᗮ.sub_mem (S'ᗮ.smul_mem _ hq) (hperp _ hu _ hq)
    exact sub_eq_zero.1 (hbot _ hA hB)
  have hqw : Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset (Formalism.MainNotions.S.allPos k)) (rhoK (k := k) (r := r) T)
      (fun q => Λ (fI k r q)) q := by
    intro t ht
    have h1 := w_wtK T t ht
    have h2 := hpw t ht
    have e : q = T.w - p := by rw [hpq]; abel
    rw [e, map_sub, h1, h2, smul_sub]
  have hpS : p ∈ spanW (k := k) (r := r) T := hle hp
  have hqS : q ∈ spanW (k := k) (r := r) T := by
    have e : q = T.w - p := by rw [hpq]; abel
    rw [e]; exact sub_mem (w_mem_spanW T) hpS
  have hfix : (fun a : Fin (2 * r + k + 1) => if h : a.val < k then (fun q => Λ (fI k r q)) ⟨a.val, h⟩ else Λ a) = Λ := by
    funext a; split_ifs <;> rfl
  have hp2 := wt_full T hε hpS hpw
  have hq2 := wt_full T hε hqS hqw
  rw [hfix] at hp2 hq2
  obtain ⟨a, ha⟩ := eq_smul_highestWeight_of_isWeight T hp2
  obtain ⟨b, hb⟩ := eq_smul_highestWeight_of_isWeight T hq2
  have hinner : ⟪p, q⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hp hq
  rw [ha, hb, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, T.w_norm] at hinner
  simp only [RCLike.ofReal_one, one_pow, mul_one] at hinner
  rcases mul_eq_zero.1 hinner with h | h
  · left
    have ha0 : a = 0 := by simpa using h
    have hq' : T.w = q := by rw [hpq, ha, ha0, zero_smul, zero_add]
    have hle' : spanW (k := k) (r := r) T ≤ S'ᗮ := spanW_le T (hq' ▸ hq) hperp
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact hbot x hx (hle' (hle hx))
  · right
    have hp' : T.w = p := by rw [hpq, hb, h, zero_smul, add_zero]
    exact spanW_le T (hp' ▸ hp) hS'
end ReciprocityTheory.ChartRestriction.DS.Lap.Base.SchurOrthogonalityLemmas
