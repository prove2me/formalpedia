-- Prove2me | solution 1 for GlobalTheory.Mem.ClassFinite.exists_finite_translates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:10:11.880374+00:00
-- url     : https://prove2.me/submissions/f9d44a31-cd9f-40b7-b3bb-3ba124d78685

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_74.hex_48.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ExistsFiniteUnitaryClassesOfDualEqSmul_87ddafdad67ddc06
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicHermitianFormGaloisMemOfMemCompletion
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Theorems.hex_ea.hex_69.Thm_GlobalTheory_Mem_ClassFinite_intLat_fg
import Theorems.hex_06.hex_23.Thm_GlobalTheory_Mem_ClassFinite_span_intLat
import Theorems.hex_73.hex_41.Thm_GlobalTheory_Mem_ClassFinite_one_tmul_mem_iff
import Theorems.hex_c3.hex_8a.Thm_GlobalTheory_Mem_ClassFinite_exists_int_bound
import Theorems.hex_0c.hex_0d.Thm_GlobalTheory_Mem_ClassFinite_map_mulVec_fv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c6.hex_8d.Thm_GlobalTheory_AdLat_Translate_fv_mem_hat
import Theorems.hex_3c.hex_1f.Thm_GlobalTheory_AdLat_Translate_mem_pre
import Theorems.hex_aa.hex_03.Thm_GlobalTheory_AdLat_Translate_mulVec_mem_hat
import Theorems.hex_04.hex_ab.Thm_GlobalTheory_AdLat_adelicHermitianFormGalois_mem_of_mem_completion
import Theorems.hex_af.hex_64.Thm_GlobalTheory_AdLat_exists_lattice_latOf
import Theorems.hex_b4.hex_36.Thm_GlobalTheory_AdLat_hermA_fv_fv
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_41.hex_85.Thm_GlobalTheory_exists_finite_unitary_classes
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
open GlobalTheory.AdLat
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ClassFinite
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Mem.ClassFinite
theorem _root_.solution [IsCMField E] (c : E ≃ₐ[F] E) (hc : ∀ x, c x = IsCMField.complexConj E x)
    (G : Matrix (Fin n) (Fin n) E) (hG : ∀ a b, c (G a b) = G b a) (hdet : G.det ≠ 0) {α : Type}
    (g : α → GL (Fin n) (RA F E))
    (hg : ∀ a x y, hermA c G ((g a).1 *ᵥ x) ((g a).1 *ᵥ y) = hermA c G x y) :
    ∃ S : Set α, S.Finite ∧ ∀ a, ∃ s ∈ S, ∃ γ : GL (Fin n) E,
      (∀ x y, ReciprocityTheory.ChartRestriction.G.FD.herm G (γ.1 *ᵥ x) (γ.1 *ᵥ y) = ReciprocityTheory.ChartRestriction.G.FD.herm G x y) ∧
      ∀ z ∈ hat F (intLat E n : Set (Fin n → E)),
        ((g s)⁻¹ * (Formalism.UG.bc (inclR (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * g a)).1 *ᵥ z ∈
          hat F (intLat E n : Set (Fin n → E)) := by
  obtain ⟨N, hN, hN1, hN2⟩ := exists_int_bound c G hdet
  choose Λ hΛ hfg hsp hhat using fun a =>
    exists_lattice_latOf F E n (intLat E n) (g a) intLat_fg span_intLat
  have hh : ∀ x y, hermA c G (fv F x) (fv F y) =
      (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] ReciprocityTheory.ChartRestriction.G.FD.herm G x y := fun x y => by
    rw [hermA_fv_fv]
    simp only [hc]
    rfl
  have hmem : ∀ a x, x ∈ Λ a ↔ ∃ z ∈ hat F (intLat E n : Set (Fin n → E)), (g a).1 *ᵥ z = fv F x :=
    fun a x => by rw [← SetLike.mem_coe, hΛ]; rfl
  have hup : ∀ a, ∀ z ∈ hat F (intLat E n : Set (Fin n → E)), (g a).1 *ᵥ z ∈ hat F (Λ a : Set (Fin n → E)) :=
    fun a z hz => by rw [← SetLike.mem_coe, hhat]; exact ⟨z, hz, rfl⟩
  obtain ⟨S, hS, H⟩ := GlobalTheory.exists_finite_unitary_classes G (fun a b => (hc _).symm.trans (hG a b)) hdet hN
    (𝔪 := ⊤) top_ne_bot Λ (fun _ => (Empty.elim : Empty → _)) (fun a => ⟨hfg a, hsp a⟩)
    (fun a x hx y hy => by
      obtain ⟨z, hz, ez⟩ := (hmem a x).1 hx
      obtain ⟨w, hw, ew⟩ := (hmem a y).1 hy
      have := hN1 z hz w hw
      rwa [← hg a, ez, ew, hh, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_tmul_mem_iff] at this)
    (fun a x hx => by
      have hz : (g a).1 *ᵥ (((g a)⁻¹).1 *ᵥ fv F x) = fv F x := by
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      refine (hmem a _).2 ⟨_, hN2 (((g a)⁻¹).1 *ᵥ fv F x) fun w hw => ?_, ?_⟩
      · rw [← hg a, hz]
        refine adelicHermitianFormGalois_mem_of_mem_completion c G (fun y hy => ?_) (hup a w hw)
        rw [hh, one_tmul_mem_iff]
        exact hx y hy
      · rw [Matrix.mulVec_smul, hz, Translate.fv_smul])
    (fun _ i => i.elim)
  refine ⟨S, hS, fun a => ?_⟩
  obtain ⟨s, hs, γ, h1, h2, -⟩ := H a
  refine ⟨s, hs, γ, h1, fun z hz => ?_⟩
  have h3 : γ.1.map (inclR (F := F) (FiniteAdeleRing (𝓞 F) F)) *ᵥ ((g a).1 *ᵥ z) ∈
      hat F (Λ s : Set (Fin n → E)) := by
    refine Translate.mulVec_mem_hat (fun x hx => ?_) (hup a z hz)
    rw [SetLike.mem_coe, Translate.mem_pre, map_mulVec_fv]
    exact Translate.fv_mem_hat ((h2 x).1 hx)
  rw [← SetLike.mem_coe, hhat] at h3
  obtain ⟨w, hw, e⟩ := h3
  rw [Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change ((g s)⁻¹).1 *ᵥ (γ.1.map (inclR (F := F) (FiniteAdeleRing (𝓞 F) F)) *ᵥ ((g a).1 *ᵥ z)) ∈ _
  rw [← e, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  exact hw
end GlobalTheory.Mem.ClassFinite
