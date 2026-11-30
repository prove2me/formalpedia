-- Prove2me | solution 1 for PositivityTheory.RgBcC.VC.GFA.adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:50:22.464003+00:00
-- url     : https://prove2.me/submissions/a7c209bc-5a70-44bb-be0a-3e8a45bf0928

import Definitions.hex_19.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_UnitaryMemGLs
import Definitions.hex_4e.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_GelFlagA
import Theorems.hex_72.hex_65.Thm_PositivityTheory_RgBcC_VC_GFA_mulVec_eq_sum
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
open Matrix Module
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.VC PositivityTheory.RgBcC.VC.GFA
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
variable {n : ℕ}
namespace PositivityTheory.RgBcC.VC.GFA
theorem _root_.solution (W₁ W₂ : Submodule ℂ (Fin n → ℂ)) (hW : W₁ ≤ W₂) :
    ∃ (g : Mat n) (blk : Fin n → ℕ), IsUnit g ∧ (∀ j, blk j ≤ 2) ∧
      (∀ c, g *ᵥ c ∈ W₁ ↔ ∀ j, blk j ≠ 0 → c j = 0) ∧ (∀ c, g *ᵥ c ∈ W₂ ↔ ∀ j, blk j = 2 → c j = 0) := by
  classical
  obtain ⟨b₁, hb₁, hspan₁, hli₁'⟩ := exists_linearIndependent ℂ (W₁ : Set (Fin n → ℂ))
  have hli₁ : LinearIndepOn ℂ id b₁ := hli₁'
  have hb₁₂ : b₁ ⊆ (W₂ : Set (Fin n → ℂ)) := hb₁.trans hW
  set b₂ := hli₁.extend hb₁₂ with hb₂def
  have hli₂ : LinearIndepOn ℂ id b₂ := hli₁.linearIndepOn_extend hb₁₂
  have hb₂W : b₂ ⊆ (W₂ : Set (Fin n → ℂ)) := hli₁.extend_subset hb₁₂
  have h12 : b₁ ⊆ b₂ := hli₁.subset_extend hb₁₂
  have hW₂s : (W₂ : Set (Fin n → ℂ)) ⊆ Submodule.span ℂ b₂ := hli₁.subset_span_extend hb₁₂
  set B := Module.Basis.extend hli₂ with hBdef
  have h23 : b₂ ⊆ Set.range B := by rw [Module.Basis.range_extend]; exact hli₂.subset_extend _
  have : Finite (hli₂.extend (Set.subset_univ b₂)) := Module.Finite.finite_basis B
  haveI : Fintype (hli₂.extend (Set.subset_univ b₂)) := Fintype.ofFinite _
  have hcard : Fintype.card (hli₂.extend (Set.subset_univ b₂)) = n := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
  set B' := B.reindex (Fintype.equivFinOfCardEq hcard) with hB'def
  have hrange : Set.range B' = Set.range B := by
    rw [hB'def, Module.Basis.coe_reindex]
    exact (Fintype.equivFinOfCardEq hcard).symm.surjective.range_comp _
  refine ⟨Matrix.of fun i j => B' j i, fun j => if B' j ∈ b₁ then 0 else if B' j ∈ b₂ then 1 else 2, ?_, ?_, ?_, ?_⟩
  · rw [← linearIndependent_cols_iff_isUnit]
    exact B'.linearIndependent
  · intro j; dsimp only; split_ifs <;> omega
  · intro c
    have e : (Matrix.of fun i j => B' j i) *ᵥ c = B'.equivFun.symm c := by
      rw [mulVec_eq_sum, Module.Basis.equivFun_symm_apply]; rfl
    have hr : ∀ j, B'.repr (B'.equivFun.symm c) j = c j := fun j => by
      have h0 := congrFun (B'.equivFun.apply_symm_apply c) j
      rwa [Module.Basis.equivFun_apply] at h0
    have hW₁ : W₁ = Submodule.span ℂ (B' '' {j | B' j ∈ b₁}) := by
      calc W₁ = Submodule.span ℂ (W₁ : Set (Fin n → ℂ)) := (Submodule.span_eq W₁).symm
        _ = Submodule.span ℂ b₁ := hspan₁.symm
        _ = _ := by
          congr 1
          ext v
          simp only [Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · intro hv
            obtain ⟨j, hj⟩ : v ∈ Set.range B' := hrange ▸ h23 (h12 hv)
            exact ⟨j, hj ▸ hv, hj⟩
          · rintro ⟨j, hj, rfl⟩; exact hj
    rw [e, hW₁, Module.Basis.mem_span_image]
    constructor
    · intro h j hj
      by_contra hc
      have hm : j ∈ ((B'.repr (B'.equivFun.symm c)).support : Set (Fin n)) := by
        rw [Finset.mem_coe, Finsupp.mem_support_iff, hr]; exact hc
      have h' : B' j ∈ b₁ := h hm
      change (if B' j ∈ b₁ then 0 else if B' j ∈ b₂ then 1 else 2) ≠ 0 at hj
      rw [if_pos h'] at hj
      exact hj rfl
    · intro h j hj
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hr] at hj
      show B' j ∈ b₁
      by_contra hb
      refine hj (h j ?_)
      show (if B' j ∈ b₁ then 0 else if B' j ∈ b₂ then 1 else 2) ≠ 0
      rw [if_neg hb]; split_ifs <;> omega
  · intro c
    have e : (Matrix.of fun i j => B' j i) *ᵥ c = B'.equivFun.symm c := by
      rw [mulVec_eq_sum, Module.Basis.equivFun_symm_apply]; rfl
    have hr : ∀ j, B'.repr (B'.equivFun.symm c) j = c j := fun j => by
      have h0 := congrFun (B'.equivFun.apply_symm_apply c) j
      rwa [Module.Basis.equivFun_apply] at h0
    have hW₂ : W₂ = Submodule.span ℂ (B' '' {j | B' j ∈ b₂}) := by
      calc W₂ = Submodule.span ℂ b₂ :=
            le_antisymm (fun x hx => hW₂s hx) (Submodule.span_le.2 hb₂W)
        _ = _ := by
          congr 1
          ext v
          simp only [Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · intro hv
            obtain ⟨j, hj⟩ : v ∈ Set.range B' := hrange ▸ h23 hv
            exact ⟨j, hj ▸ hv, hj⟩
          · rintro ⟨j, hj, rfl⟩; exact hj
    rw [e, hW₂, Module.Basis.mem_span_image]
    constructor
    · intro h j hj
      by_contra hc
      have hm : j ∈ ((B'.repr (B'.equivFun.symm c)).support : Set (Fin n)) := by
        rw [Finset.mem_coe, Finsupp.mem_support_iff, hr]; exact hc
      have h' : B' j ∈ b₂ := h hm
      change (if B' j ∈ b₁ then 0 else if B' j ∈ b₂ then 1 else 2) = 2 at hj
      by_cases h1 : B' j ∈ b₁
      · rw [if_pos h1] at hj; exact absurd hj (by decide)
      · rw [if_neg h1, if_pos h'] at hj; exact absurd hj (by decide)
    · intro h j hj
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hr] at hj
      show B' j ∈ b₂
      by_contra hb
      have hb1 : B' j ∉ b₁ := fun h1 => hb (h12 h1)
      refine hj (h j ?_)
      show (if B' j ∈ b₁ then 0 else if B' j ∈ b₂ then 1 else 2) = 2
      rw [if_neg hb1, if_neg hb]
end PositivityTheory.RgBcC.VC.GFA
