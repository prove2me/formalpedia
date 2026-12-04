-- Prove2me | solution 1 for GlobalTheory.PiTensorCommute.mem_span_map_of_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:11.629238+00:00
-- url     : https://prove2.me/submissions/e52e344c-b7fd-4abe-aa0f-4a1f49661df7

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_2c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpanTprodOfCommuteAtEachPlace
import Theorems.hex_71.hex_54.Thm_GlobalTheory_PiTensorCommute_eq_zero_of_forall_dualDistrib
import Theorems.hex_91.hex_b0.Thm_GlobalTheory_PiTensorCommute_piTensorHomMap_eq_zero
import Theorems.hex_46.hex_48.Thm_GlobalTheory_PiTensorCommute_mem_range_piTensorHomMap
import Theorems.hex_9c.hex_5b.Thm_GlobalTheory_PiTensorCommute_commDefect_apply
import Theorems.hex_7b.hex_75.Thm_GlobalTheory_PiTensorCommute_apply_lift_sliceML
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PiTensorCommute_lift_sliceML_map_update
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PiTensorCommute_dualDistrib_map
import Theorems.hex_d8.hex_04.Thm_GlobalTheory_PiTensorCommute_piTensorHomMap_map_update
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.PiTensorCommute
open Module
namespace GlobalTheory.PiTensorCommute
theorem _root_.solution :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (V W : ι → Type) [∀ τ, AddCommGroup (V τ)]
      [∀ τ, Module ℂ (V τ)] [∀ τ, AddCommGroup (W τ)] [∀ τ, Module ℂ (W τ)]
      [∀ τ, FiniteDimensional ℂ (V τ)] (R : ∀ τ, Set ((V τ →ₗ[ℂ] V τ) × (W τ →ₗ[ℂ] W τ)))
      (Q : PiTensorProduct ℂ V →ₗ[ℂ] PiTensorProduct ℂ W),
      (∀ τ, ∀ p ∈ R τ, Q ∘ₗ PiTensorProduct.map
          (Function.update (fun σ => (LinearMap.id : V σ →ₗ[ℂ] V σ)) τ p.1) =
        PiTensorProduct.map (Function.update (fun σ => (LinearMap.id : W σ →ₗ[ℂ] W σ)) τ p.2) ∘ₗ Q) →
      Q ∈ Submodule.span ℂ {T | ∃ t : ∀ τ, V τ →ₗ[ℂ] W τ,
        (∀ τ, ∀ p ∈ R τ, t τ ∘ₗ p.1 = p.2 ∘ₗ t τ) ∧ T = PiTensorProduct.map t} := by
  intro ι _ _ V W _ _ _ _ _ R Q hQ
  let E := fun σ => V σ →ₗ[ℂ] W σ
  let H : ∀ τ, Submodule ℂ (E τ) := fun τ => ⨅ p ∈ R τ, LinearMap.ker (commDefect p)
  have memH : ∀ τ (t : E τ), t ∈ H τ ↔ ∀ p ∈ R τ, t ∘ₗ p.1 = p.2 ∘ₗ t := by
    intro τ t
    simp only [H, Submodule.mem_iInf, LinearMap.mem_ker]
    exact forall₂_congr fun p _ => sub_eq_zero
  choose g hg using fun τ =>
    LinearMap.exists_leftInverse_of_injective (H τ).subtype (H τ).ker_subtype
  let π : ∀ σ, E σ →ₗ[ℂ] E σ := fun σ => (H σ).subtype ∘ₗ g σ
  have hπmem : ∀ τ t, π τ t ∈ H τ := fun τ t => (g τ t).2
  have hπfix : ∀ τ t, t ∈ H τ → π τ t = t := by
    intro τ t ht
    have := LinearMap.congr_fun (hg τ) ⟨t, ht⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.id_apply] at this
    simp [π, this]
  obtain ⟨y, rfl⟩ := mem_range_piTensorHomMap Q
  have hz : ∀ τ, ∀ p ∈ R τ,
      PiTensorProduct.map (Function.update (fun σ => (LinearMap.id : E σ →ₗ[ℂ] E σ)) τ
        (commDefect p)) y = 0 := by
    intro τ p hp
    apply piTensorHomMap_eq_zero
    rw [piTensorHomMap_map_update, hQ τ p hp, sub_self]
  have OP : ∀ (ψ : ∀ σ, Module.Dual ℂ (E σ)) τ,
      PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ ψ) y =
        PiTensorProduct.dualDistrib
          (PiTensorProduct.tprod ℂ (Function.update ψ τ (ψ τ ∘ₗ π τ))) y := by
    intro ψ τ
    have hKH : PiTensorProduct.lift (sliceML ψ τ) y ∈ H τ := by
      rw [memH]
      intro p hp
      have := lift_sliceML_map_update ψ τ (commDefect p) y
      rw [hz τ p hp, map_zero, commDefect_apply] at this
      exact (sub_eq_zero.1 this.symm)
    have h1 := apply_lift_sliceML ψ τ (ψ τ) y
    rw [Function.update_eq_self] at h1
    rw [← h1, ← apply_lift_sliceML, LinearMap.comp_apply, hπfix _ _ hKH]
  have TEL : ∀ s : Finset ι, ∀ ψ : ∀ σ, Module.Dual ℂ (E σ),
      PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℂ ψ) y =
        PiTensorProduct.dualDistrib
          (PiTensorProduct.tprod ℂ fun σ => if σ ∈ s then ψ σ ∘ₗ π σ else ψ σ) y := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro ψ; simp
    | insert τ s hτ ih =>
      intro ψ
      rw [ih ψ, OP _ τ]
      have e : Function.update (fun σ => if σ ∈ s then ψ σ ∘ₗ π σ else ψ σ) τ
          ((if τ ∈ s then ψ τ ∘ₗ π τ else ψ τ) ∘ₗ π τ) =
          fun σ => if σ ∈ insert τ s then ψ σ ∘ₗ π σ else ψ σ := by
        funext σ
        by_cases h : σ = τ
        · subst h; simp [hτ]
        · simp [Function.update_of_ne h, h]
      rw [e]
  have hy : y = PiTensorProduct.map π y := by
    rw [← sub_eq_zero]
    apply eq_zero_of_forall_dualDistrib
    intro ψ
    rw [map_sub, dualDistrib_map, TEL Finset.univ ψ]
    simp
  have key : ∀ x : PiTensorProduct ℂ E,
      PiTensorProduct.piTensorHomMap (PiTensorProduct.map π x) ∈ Submodule.span ℂ
        {T | ∃ t : ∀ τ, V τ →ₗ[ℂ] W τ,
          (∀ τ, ∀ p ∈ R τ, t τ ∘ₗ p.1 = p.2 ∘ₗ t τ) ∧ T = PiTensorProduct.map t} := by
    intro x
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r t =>
      rw [map_smul, map_smul, PiTensorProduct.map_tprod, PiTensorProduct.piTensorHomMap_tprod_eq_map]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨fun σ => π σ (t σ), fun τ p hp => (memH τ _).1 (hπmem τ _) p hp, rfl⟩)
    | add a b ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
  rw [hy]
  exact key y
end GlobalTheory.PiTensorCommute
