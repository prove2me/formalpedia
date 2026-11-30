-- Prove2me | solution 1 for GroundTheory.Automorphic.ContragredientTranspose.transl_mem_relT_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:58:48.380519+00:00
-- url     : https://prove2.me/submissions/98e025ff-f4c5-4efd-8c9c-cedad5d78d7f

import Mathlib
import Definitions.hex_3b.hex_3a.Def_GroundTheory_AutomorphicForms_WhittakerOrbit
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_90.hex_e1.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_MatrixSimilarity
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Theorems.hex_1b.hex_c3.Thm_GroundTheory_Automorphic_ContragredientTranspose_transposeHomeo_apply
import Theorems.hex_b6.hex_7c.Thm_GroundTheory_Automorphic_ContragredientTranspose_comp_transposeGL_mem
import Theorems.hex_ef.hex_65.Thm_GroundTheory_Automorphic_ContragredientTranspose_thetaC_inv
import Theorems.hex_0f.hex_34.Thm_P2M_GroundTheory_Automorphic_ContragredientTranspose_transposeGL_smul__830060f4e8c6
import Theorems.hex_50.hex_f6.Thm_GroundTheory_Automorphic_ContragredientTranspose_transl_comp_transposeGL
import Theorems.hex_b0.hex_ee.Thm_GroundTheory_Automorphic_ContragredientTranspose_univ_conj_stable
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_df.hex_e6.Thm_GroundTheory_Automorphic_Whittaker_sub_mem_relSpan
import Theorems.hex_f7.hex_d0.Thm_GroundTheory_Automorphic_Whittaker_transl_add
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
import Theorems.hex_b7.hex_71.Thm_GroundTheory_Automorphic_Whittaker_transl_mem_supportedIn
import Theorems.hex_1e.hex_ce.Thm_GroundTheory_Automorphic_Whittaker_transl_mul
import Theorems.hex_6c.hex_f4.Thm_GroundTheory_Automorphic_Whittaker_transl_smul
import Theorems.hex_e5.hex_6c.Thm_GroundTheory_Automorphic_Whittaker_transl_sub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply


attribute [local simp] GroundTheory.Automorphic.ContragredientTranspose.transposeHomeo_apply

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose
open Set Filter Topology MulAction Matrix GroundTheory.Automorphic.Whittaker
variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}
namespace GroundTheory.Automorphic.ContragredientTranspose
theorem _root_.solution (h : ConjAct (GL (Fin n) F)) {f : GL (Fin n) F → ℂ}
    (hf : f ∈ relT (univ : Set (GL (Fin n) F))) : transl h f ∈ relT (univ : Set (GL (Fin n) F)) := by
  let m : (GL (Fin n) F → ℂ) →ₗ[ℂ] (GL (Fin n) F → ℂ) :=
    { toFun := transl h
      map_add' := transl_add h
      map_smul' := fun c f => transl_smul h c f }
  have hτrel : ∀ k : ConjAct (GL (Fin n) F), ∀ f ∈ supportedIn (univ : Set (GL (Fin n) F)),
      (fun x => (transl k f - f) (transposeGL x)) ∈ relT (univ : Set (GL (Fin n) F)) := by
    intro k f hf
    have e : (fun x => (transl k f - f) (transposeGL x)) =
        transl (thetaC k) (fun x => f (transposeGL x)) - (fun x => f (transposeGL x)) := by
      rw [← transl_comp_transposeGL]
      rfl
    rw [e]
    have := sub_mem_relSpan (1 : ConjAct (GL (Fin n) F) →* ℂ) (thetaC k)
      (comp_transposeGL_mem (fun _ => Iff.rfl) hf)
    rw [MonoidHom.one_apply, one_smul] at this
    exact le_sup_left (b := tauSpan univ) this
  suffices relT (univ : Set (GL (Fin n) F)) ≤ (relT univ).comap m from this hf
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨k, f, hf, rfl⟩
    show transl h (transl k f - (1 : ConjAct (GL (Fin n) F) →* ℂ) k • f) ∈ relT univ
    rw [MonoidHom.one_apply, one_smul, transl_sub, ← transl_mul]
    have e : h * k = (h * k * h⁻¹) * h := by group
    rw [e, transl_mul]
    have := sub_mem_relSpan (1 : ConjAct (GL (Fin n) F) →* ℂ) (h * k * h⁻¹)
      (transl_mem_supportedIn univ_conj_stable h hf)
    rw [MonoidHom.one_apply, one_smul] at this
    exact le_sup_left (b := tauSpan univ) this
  · rintro _ ⟨f, hf, rfl⟩
    show transl h (f + fun x => f (transposeGL x)) ∈ relT univ
    have hf' := transl_mem_supportedIn univ_conj_stable h hf
    have e : transl h (f + fun x => f (transposeGL x)) =
        (transl h f + fun x => transl h f (transposeGL x)) +
        ((fun x => (transl (thetaC h) f - f) (transposeGL x)) -
          (fun x => (transl h f - f) (transposeGL x))) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, transl_apply, transposeGL_smul', thetaC_inv]
      ring
    rw [e]
    refine add_mem (le_sup_right (a := relSpan (1 : ConjAct (GL (Fin n) F) →* ℂ) univ)
      (Submodule.subset_span ⟨transl h f, hf', rfl⟩)) (sub_mem (hτrel _ f hf) (hτrel h f hf))
end GroundTheory.Automorphic.ContragredientTranspose
