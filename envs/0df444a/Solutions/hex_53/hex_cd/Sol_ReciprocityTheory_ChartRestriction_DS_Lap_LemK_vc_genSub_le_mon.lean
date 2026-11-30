-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.vc_genSub_le_mon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:52:18.952024+00:00
-- url     : https://prove2.me/submissions/07b943ab-749f-48d1-9299-45b39a1b9173

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_f4.hex_7f.Def_Lemmata_SmulListSum_SmulListSum
import Definitions.hex_20.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_VermaConeA
import Theorems.hex_d1.hex_b6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vc_genSub_le
import Theorems.hex_9b.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_vc_sup_stable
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
theorem _root_.solution (T : Fin n → Fin n → Module.End ℂ U) (hT : IsGlRep T) (v : U)
    (F : Submodule ℂ U) (hF : ∀ a b, ∀ x ∈ F, T a b x ∈ F) (hlow : ∀ a b, b < a → T a b v ∈ F)
    (hdiag : ∀ a, ∃ c : ℂ, T a a v = c • v) :
    genSub T (Submodule.span ℂ {v}) ≤ Submodule.span ℂ (vcMonAll T v) ⊔ F := by
  have hz : ∀ w, w ∈ vcMon T v 0 → w = v := fun w hw => hw
  have hv0 : v ∈ vcMon T v 0 := by
    show v ∈ ({v} : Set U)
    exact Set.mem_singleton v
  have hs : ∀ k w, w ∈ vcMon T v (k + 1) → ∃ a b, a < b ∧ ∃ x ∈ vcMon T v k, w = T a b x :=
    fun k w hw => hw
  have hn : ∀ k a b, a < b → ∀ x ∈ vcMon T v k, T a b x ∈ vcMon T v (k + 1) := by
    intro k a b hab x hx
    show ∃ a' b', a' < b' ∧ ∃ y ∈ vcMon T v k, T a b x = T a' b' y
    exact ⟨a, b, hab, x, hx, rfl⟩
  have hmon : ∀ k, ∀ w ∈ vcMon T v k, w ∈ Submodule.span ℂ (vcMonAll T v) ⊔ F := by
    intro k w hw
    refine Submodule.mem_sup_left (Submodule.subset_span ?_)
    show w ∈ ⋃ k, vcMon T v k
    exact Set.mem_iUnion.mpr ⟨k, hw⟩
  have hup : ∀ c d, c < d → ∀ y ∈ Submodule.span ℂ (vcMonAll T v) ⊔ F,
      T c d y ∈ Submodule.span ℂ (vcMonAll T v) ⊔ F := by
    intro c d hcd
    refine vc_sup_stable (T c d) ?_ (hF c d)
    intro w hw
    obtain ⟨k, hk⟩ : ∃ k, w ∈ vcMon T v k := by simpa [vcMonAll] using hw
    exact hmon (k + 1) _ (hn k c d hcd w hk)
  have hstab : ∀ k, ∀ a b, ∀ w ∈ vcMon T v k,
      T a b w ∈ Submodule.span ℂ (vcMonAll T v) ⊔ F := by
    intro k
    induction k with
    | zero =>
      intro a b w hw
      rw [hz w hw]
      rcases lt_trichotomy a b with h | h | h
      · exact hmon 1 _ (hn 0 a b h v hv0)
      · rw [h]
        obtain ⟨c, hc⟩ := hdiag b
        rw [hc]
        exact Submodule.smul_mem _ c (hmon 0 v hv0)
      · exact Submodule.mem_sup_right (hlow a b h)
    | succ k ih =>
      intro a b w hw
      obtain ⟨c, d, hcd, x, hx, rfl⟩ := hs k w hw
      have hc := LinearMap.congr_fun (hT a b c d) x
      have e : (T a b * T c d - T c d * T a b) x = T a b (T c d x) - T c d (T a b x) := by
        first
          | rfl
          | simp [LinearMap.sub_apply, Module.End.mul_apply]
          | simp [LinearMap.sub_apply, LinearMap.mul_apply]
      rw [e, sub_eq_iff_eq_add] at hc
      rw [hc]
      refine Submodule.add_mem _ ?_ (hup c d hcd _ (ih a b x hx))
      rw [LinearMap.sub_apply]
      refine Submodule.sub_mem _ ?_ ?_
      · split_ifs
        · exact ih a d x hx
        · rw [LinearMap.zero_apply]
          exact Submodule.zero_mem _
      · split_ifs
        · exact ih c b x hx
        · rw [LinearMap.zero_apply]
          exact Submodule.zero_mem _
  refine vc_genSub_le T (Submodule.span ℂ {v}) _ ?_ ?_
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hmon 0 v hv0
  · intro a b y hy
    refine vc_sup_stable (T a b) ?_ (hF a b) y hy
    intro w hw
    obtain ⟨k, hk⟩ : ∃ k, w ∈ vcMon T v k := by simpa [vcMonAll] using hw
    exact hstab k a b w hk
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
