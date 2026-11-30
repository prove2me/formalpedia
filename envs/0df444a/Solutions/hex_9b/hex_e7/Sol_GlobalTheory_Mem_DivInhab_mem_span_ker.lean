-- Prove2me | solution 1 for GlobalTheory.Mem.DivInhab.mem_span_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:46:59.065128+00:00
-- url     : https://prove2.me/submissions/8bb326ea-fa10-41ec-9417-97c9b91055ee

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
import Definitions.hex_22.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeEmbeddingMemUnitGroup
import Theorems.hex_1e.hex_c6.Thm_GlobalTheory_Mem_DivInhab_exists_extension
import Theorems.hex_d5.hex_fc.Thm_Formalism_BasicNotions_descend_spec
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open Formalism.BasicNotions NumberField Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivInhab
variable {K V M ι : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup M] [Module ℂ M] [Fintype ι]
  {σ : K →+* ℂ} (e : V →ₛₗ[σ] M) (b : Module.Basis ι K V)
namespace GlobalTheory.Mem.DivInhab
theorem _root_.solution (h : LinearIndependent ℂ (fun i => e (b i))) {S : Type} [Fintype S] (T : S → M →ₗ[ℂ] M)
    (hT : ∀ v x, ∃ y, e y = T v (e x)) {φ : M} (hφ : φ ∈ Submodule.span ℂ (Set.range fun i => e (b i)))
    (h0 : ∀ v, T v φ = 0) : φ ∈ Submodule.span ℂ (e '' {x | ∀ v, T v (e x) = 0}) := by
  classical
  have hinj := inj_of_li σ e b h
  let N : S → V →ₗ[K] V := fun v => descend e e hinj (T v) (hT v)
  have hN : ∀ v x, e (N v x) = T v (e x) := fun v x => descend_spec e e hinj (T v) (hT v) x
  let N' : V →ₗ[K] (S → V) := LinearMap.pi N
  obtain ⟨r, hr⟩ := N'.rangeRestrict.exists_rightInverse_of_surjective N'.range_rangeRestrict
  obtain ⟨s, hs⟩ := LinearMap.exists_extend r
  have hsN : ∀ x, N' (s (N' x)) = N' x := by
    intro x
    have h1 := LinearMap.congr_fun hs ⟨N' x, ⟨x, rfl⟩⟩
    have h2 := congrArg Subtype.val (LinearMap.congr_fun hr ⟨N' x, ⟨x, rfl⟩⟩)
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
    rw [h1]
    exact h2
  let p : V →ₗ[K] V := LinearMap.id - s ∘ₗ N'
  have hp : ∀ x v, T v (e (p x)) = 0 := by
    intro x v
    have h1 : N' (p x) = 0 := by simp [p, hsN]
    have h2 : N v (p x) = 0 := congrFun h1 v
    rw [← hN, h2, map_zero]
  obtain ⟨P, hP⟩ := exists_extension e b h (e.comp p)
  choose Sx hSx using fun v => exists_extension e b h (e.comp (s ∘ₗ LinearMap.single K (fun _ : S => V) v))
  have key : ∀ ψ ∈ Submodule.span ℂ (Set.range fun i => e (b i)),
      ψ = P ψ + ∑ v, Sx v (T v ψ) ∧ P ψ ∈ Submodule.span ℂ (e '' {x | ∀ v, T v (e x) = 0}) := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨i, rfl⟩ := hψ
      refine ⟨?_, ?_⟩
      · simp only [← hN, hSx, hP, LinearMap.comp_apply]
        rw [← map_sum e, ← map_sum s, ← map_add]
        congr 1
        have : ∑ v, LinearMap.single K (fun _ : S => V) v (N v (b i)) = N' (b i) := by
          funext w; simp [N', Finset.sum_apply, Pi.single_apply]
        rw [this]; simp [p]
      · rw [hP]; exact Submodule.subset_span ⟨p (b i), hp _, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      refine ⟨?_, by rw [map_add]; exact Submodule.add_mem _ hx.2 hy.2⟩
      simp only [map_add, Finset.sum_add_distrib]
      conv_lhs => rw [hx.1, hy.1]
      abel
    | smul a x _ hx =>
      refine ⟨?_, by rw [map_smul]; exact Submodule.smul_mem _ _ hx.2⟩
      simp only [map_smul]
      rw [← Finset.smul_sum, ← smul_add, ← hx.1]
  obtain ⟨h1, h2⟩ := key φ hφ
  rw [h1]
  simpa [h0] using h2
end GlobalTheory.Mem.DivInhab
