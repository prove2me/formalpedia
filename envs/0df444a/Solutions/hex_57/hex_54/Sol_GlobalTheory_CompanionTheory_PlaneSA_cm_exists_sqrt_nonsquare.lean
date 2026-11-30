-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.cm_exists_sqrt_nonsquare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:51:06.522044+00:00
-- url     : https://prove2.me/submissions/eeb11127-ca8c-434e-81da-64fa69b5c2d1

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_af.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CmExtensionImaginaryGenerator
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA
namespace GlobalTheory.CompanionTheory.PlaneSA
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∃ d : F, (∀ r : F, r ^ 2 ≠ d) ∧ ∃ ξ : E, ξ ^ 2 = algebraMap F E d ∧ σ ξ = -ξ := by
  intro F E _ _ _ _ _ σ h
  obtain ⟨-, hC, h2, hconj⟩ := h
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)

  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  set τ : E →+* ℂ := w.embedding with hτ

  have hne : ∃ e : E, σ e ≠ e := by
    by_contra hall
    push_neg at hall
    have hreal : ComplexEmbedding.IsReal τ := by
      rw [ComplexEmbedding.isReal_iff]
      ext x
      have := hconj τ x
      rw [hall x] at this
      simpa [ComplexEmbedding.conjugate_coe_eq] using this.symm
    exact (InfinitePlace.not_isReal_iff_isComplex.mpr (hC.isComplex w))
      (InfinitePlace.isReal_iff.mpr hreal)

  have hinv : ∀ x, σ (σ x) = x := by
    intro x
    apply τ.injective
    rw [hconj, hconj, star_star]
  obtain ⟨e, he⟩ := hne
  set ξ : E := e - σ e with hξ
  have hξ0 : ξ ≠ 0 := fun h0 => he (sub_eq_zero.mp h0).symm
  have hσξ : σ ξ = -ξ := by
    simp only [hξ, map_sub, hinv, neg_sub]
  have h2E : (2 : E) ≠ 0 := two_ne_zero

  have hli : LinearIndependent F ![(1 : E), ξ] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hst' : algebraMap F E s + algebraMap F E t * ξ = 0 := by
      simpa [Algebra.smul_def] using hst
    have hσ' : algebraMap F E s - algebraMap F E t * ξ = 0 := by
      have := congrArg σ hst'
      simpa [map_add, map_mul, AlgHom.commutes, hσξ, sub_eq_add_neg] using this
    have hs : algebraMap F E s = 0 := by
      have : 2 * algebraMap F E s = 0 := by linear_combination hst' + hσ'
      exact (mul_eq_zero.mp this).resolve_left h2E
    have ht : algebraMap F E t * ξ = 0 := by
      have : 2 * (algebraMap F E t * ξ) = 0 := by linear_combination hst' - hσ'
      exact (mul_eq_zero.mp this).resolve_left h2E
    refine ⟨(map_eq_zero _).mp hs, (map_eq_zero _).mp ((mul_eq_zero.mp ht).resolve_right hξ0)⟩
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [h2])
  have hmem : ξ ^ 2 ∈ Submodule.span F (Set.range ![(1 : E), ξ]) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  rw [Fin.sum_univ_two] at hc
  have hc' : algebraMap F E (c 0) + algebraMap F E (c 1) * ξ = ξ ^ 2 := by
    simpa [Algebra.smul_def] using hc
  have hc'' : algebraMap F E (c 0) - algebraMap F E (c 1) * ξ = ξ ^ 2 := by
    have := congrArg σ hc'
    simpa [map_add, map_mul, map_pow, AlgHom.commutes, hσξ, sub_eq_add_neg] using this
  have hb : algebraMap F E (c 1) * ξ = 0 := by
    have : 2 * (algebraMap F E (c 1) * ξ) = 0 := by linear_combination hc' - hc''
    exact (mul_eq_zero.mp this).resolve_left h2E
  have hsq : ξ ^ 2 = algebraMap F E (c 0) := by
    rw [← hc', hb, add_zero]
  refine ⟨c 0, ?_, ξ, hsq, hσξ⟩
  intro r hr
  have hfix : ∀ x : F, σ (algebraMap F E x) = algebraMap F E x := σ.commutes
  have hprod : (ξ - algebraMap F E r) * (ξ + algebraMap F E r) = 0 := by
    have : algebraMap F E (c 0) = algebraMap F E r ^ 2 := by rw [← hr, map_pow]
    linear_combination hsq + this
  have hcontra : ξ = -ξ := by
    rcases mul_eq_zero.mp hprod with h0 | h0
    · have hx : ξ = algebraMap F E r := sub_eq_zero.mp h0
      rw [← hσξ, hx, hfix]
    · have hx : ξ = -algebraMap F E r := eq_neg_of_add_eq_zero_left h0
      rw [← hσξ, hx, map_neg, hfix]
  have : 2 * ξ = 0 := by linear_combination hcontra
  exact hξ0 ((mul_eq_zero.mp this).resolve_left h2E)
end GlobalTheory.CompanionTheory.PlaneSA
