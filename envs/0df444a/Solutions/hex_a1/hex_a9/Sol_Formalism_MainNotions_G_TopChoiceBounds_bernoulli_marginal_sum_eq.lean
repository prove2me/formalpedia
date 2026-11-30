-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bernoulli_marginal_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:48:33.546135+00:00
-- url     : https://prove2.me/submissions/e312f353-9a4f-4872-9620-5c5ca1eac903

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
import Theorems.hex_74.hex_63.Thm_Formalism_MainNotions_G_TopChoiceBounds_sum_powerset_union_eq
import Theorems.hex_3f.hex_6e.Thm_Formalism_MainNotions_G_TopChoiceBounds_bernoulli_weight_union_eq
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (δ : ℝ) (n : ℕ) (φ : ℕ → α) (hφ : Set.InjOn φ (range n : Set ℕ)) (F : Finset ℕ → ℝ) :
    ∑ T : Finset α, F ((range n).filter (fun i => φ i ∈ T)) * UnusedSlot33.bern δ T =
      ∑ S ∈ (range n).powerset, F S * (δ ^ S.card * (1 - δ) ^ (n - S.card)) := by
  set Z : Finset α := (range n).image φ with hZdef
  have hZ : Z.card = n := by rw [hZdef, card_image_of_injOn hφ, card_range]
  have hdis : Disjoint Z Zᶜ := disjoint_compl_right
  have hcard : Fintype.card α = (Z ∪ Zᶜ).card := by rw [union_compl, card_univ]
  have h0 : ∑ T : Finset α, F ((range n).filter (fun i => φ i ∈ T)) * UnusedSlot33.bern δ T =
      ∑ T ∈ (Z ∪ Zᶜ).powerset, F ((range n).filter (fun i => φ i ∈ T)) * UnusedSlot33.bern δ T := by
    rw [union_compl, powerset_univ]
  rw [h0, sum_powerset_union_eq Z Zᶜ hdis]
  have hinner : ∀ a ∈ Z.powerset,
      ∑ b ∈ Zᶜ.powerset, F ((range n).filter (fun i => φ i ∈ a ∪ b)) * UnusedSlot33.bern δ (a ∪ b) =
        F ((range n).filter (fun i => φ i ∈ a)) * (δ ^ a.card * (1 - δ) ^ (n - a.card)) := by
    intro a ha
    have ha' := mem_powerset.1 ha
    have hstep : ∀ b ∈ Zᶜ.powerset, F ((range n).filter (fun i => φ i ∈ a ∪ b)) * UnusedSlot33.bern δ (a ∪ b) =
        (F ((range n).filter (fun i => φ i ∈ a)) * (δ ^ a.card * (1 - δ) ^ (n - a.card))) *
          (δ ^ b.card * (1 - δ) ^ (Zᶜ.card - b.card)) := by
      intro b hb
      have hb' := mem_powerset.1 hb
      have e1 : (range n).filter (fun i => φ i ∈ a ∪ b) = (range n).filter (fun i => φ i ∈ a) := by
        apply filter_congr
        intro i hi
        rw [mem_union]
        constructor
        · rintro (h | h)
          · exact h
          · exact absurd (mem_image_of_mem φ hi) (mem_compl.1 (hb' h))
        · exact Or.inl
      rw [e1]
      unfold UnusedSlot33.bern
      rw [hcard, bernoulli_weight_union_eq δ hdis ha' hb', hZ]
      ring
    rw [sum_congr rfl hstep, ← mul_sum, Finset.sum_pow_mul_eq_add_pow]
    simp
  rw [sum_congr rfl hinner]
  have himg : ∀ a ∈ Z.powerset, ((range n).filter (fun i => φ i ∈ a)).image φ = a := by
    intro a ha
    have ha' := mem_powerset.1 ha
    ext y
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hi⟩, rfl⟩
      exact hi
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (ha' hy)
      exact ⟨i, ⟨hi, hy⟩, rfl⟩
  apply Finset.sum_nbij' (fun a => (range n).filter (fun i => φ i ∈ a)) (fun S => S.image φ)
  · intro a _
    exact mem_powerset.2 (filter_subset _ _)
  · intro S hS
    exact mem_powerset.2 (image_subset_image (mem_powerset.1 hS))
  · exact himg
  · intro S hS
    have hS' := mem_powerset.1 hS
    ext i
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hi, j, hj, e⟩
      have : j = i := hφ (by exact_mod_cast hS' hj) (by exact_mod_cast hi) e
      exact this ▸ hj
    · intro hi
      exact ⟨hS' hi, i, hi, rfl⟩
  · intro a ha
    have hc : a.card = ((range n).filter (fun i => φ i ∈ a)).card := by
      conv_lhs => rw [← himg a ha]
      apply card_image_of_injOn
      intro i hi j hj e
      exact hφ (by exact_mod_cast (mem_filter.1 (by exact_mod_cast hi)).1)
        (by exact_mod_cast (mem_filter.1 (by exact_mod_cast hj)).1) e
    rw [hc]
end Formalism.MainNotions.G.TopChoiceBounds
