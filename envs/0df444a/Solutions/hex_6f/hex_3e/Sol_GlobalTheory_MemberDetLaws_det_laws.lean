-- Prove2me | solution 1 for GlobalTheory.MemberDetLaws.det_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:20:12.930853+00:00
-- url     : https://prove2.me/submissions/0b32c503-fa54-413c-ada7-cfdb2cc9f48a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary
import Theorems.hex_92.hex_20.Thm_GlobalTheory_MemberDetLaws_exists_potential
import Theorems.hex_78.hex_e8.Thm_GlobalTheory_MemberDetLaws_smulLat_one
import Theorems.hex_77.hex_11.Thm_GlobalTheory_MemberDetLaws_smulLat_mul
import Theorems.hex_10.hex_bb.Thm_GlobalTheory_MemberDetLaws_invProd_coe
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_45.hex_b3.Thm_Formalism_FrobeniusOrbits_galE_mem_Psi_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a1.hex_ce.Thm_Formalism_HC_HostAx_galE_mem_Psi_iff
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_b9.Thm_GlobalTheory_Mem_StabDet_isIntegral_det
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
import Theorems.hex_7c.hex_8e.Thm_UpperTheory_Reformulated_B_Ybf4_isIntegral_det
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


section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.DIV
namespace GlobalTheory.MemberDetLaws
private theorem pow_eq_one_of_unitary {R : Ranks} (H : Formalism.BasicNotions.Host R) :
    letI := H.cmStar; ∀ z : H.E, z ∈ unitary H.E → IsIntegral ℤ z → ∃ m : ℕ, 0 < m ∧ z ^ m = 1 := by
  letI := H.cmStar
  intro z hu hz
  have := H.isCMField_hostE
  obtain ⟨n, hn, hp⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one H.E ℂ hz (fun φ => by
    have h1 : star z * z = 1 := hu.1
    have h2 : φ (star z) = starRingEnd ℂ (φ z) := IsCMField.complexEmbedding_complexConj H.E φ z
    have h3 := congrArg φ h1
    rw [map_mul, h2, map_one, Complex.conj_mul'] at h3
    have h4 : ‖φ z‖ ^ 2 = 1 := by exact_mod_cast h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4)
  exact ⟨n, hn, hp⟩
private theorem prod_emb_eq_one {R : Ranks} (H : Formalism.BasicNotions.Host R) [Fintype R.Psi] (x : H.E)
    (hx : ∃ m : ℕ, 0 < m ∧ x ^ m = 1) : ∏ τ : R.Psi, H.emb (τ : R.GG) x = 1 := by
  classical
  have := H.galois
  have : IsGalois H.K H.E := IsGalois.tower_top_of_isGalois ℚ _ _
  have h := Algebra.norm_eq_prod_automorphisms H.K x
  rw [H.der.norm_mu x hx, map_one] at h
  have h2 := congrArg H.φ₀ h
  rw [map_one, map_prod] at h2
  rw [h2]
  symm
  have hmem : ∀ σ : H.E ≃ₐ[H.K] H.E, H.gal (σ.restrictScalars ℚ) ∈ R.Psi := fun σ =>
    (H.galE_mem_Psi_iff _).2 (σ.commutes ⟨H.sqd, IntermediateField.mem_adjoin_simple_self ℚ _⟩)
  refine Fintype.prod_bijective (fun σ : H.E ≃ₐ[H.K] H.E => (⟨H.gal (σ.restrictScalars ℚ), hmem σ⟩ : R.Psi))
    ⟨fun σ τ hst => ?_, fun g => ?_⟩ _ _ fun σ => ?_
  · exact AlgEquiv.restrictScalars_injective ℚ (H.gal.injective (congrArg Subtype.val hst))
  · have hfix : H.gal.symm g.1 H.sqd = H.sqd :=
      (H.galE_mem_Psi_iff _).1 (by
        show H.gal (H.gal.symm g.1) ∈ _
        rw [MulEquiv.apply_symm_apply]; exact g.2)
    have hK : ∀ y : H.K, H.gal.symm g.1 (y : H.E) = y := by
      have hle : H.K ≤ IntermediateField.fixedField (Subgroup.zpowers (H.gal.symm g.1)) := by
        refine IntermediateField.adjoin_simple_le_iff.2 ?_
        rw [IntermediateField.mem_fixedField_iff]
        intro f hf
        exact (Subgroup.zpowers_le.2
          (show H.gal.symm g.1 ∈ MulAction.stabilizer (H.E ≃ₐ[ℚ] H.E) H.sqd from hfix)) hf
      intro y
      exact (IntermediateField.mem_fixedField_iff _ _).1 (hle y.2) _ (Subgroup.mem_zpowers _)
    refine ⟨AlgEquiv.ofRingEquiv (f := (H.gal.symm g.1).toRingEquiv) hK, Subtype.ext ?_⟩
    exact H.gal.apply_symm_apply g.1
  · show H.φ₀ (σ x) = H.φ₀ (H.gal.symm (H.gal (σ.restrictScalars ℚ)) x)
    rw [MulEquiv.symm_apply_apply]
    rfl
end GlobalTheory.MemberDetLaws
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.DIV
open GlobalTheory GlobalTheory.MemberDetLaws
namespace GlobalTheory.MemberDetLaws
theorem _root_.solution : ∀ (R : Ranks) (H : Formalism.BasicNotions.Host R), letI := H.cmStar; ∃ (e1 : unitary H.E →* ℂˣ) (rel : ∀ N, SDLat H.E N → SDLat H.E N → ℂˣ ⧸ (⊥ : Subgroup ℂˣ)), (∀ z : unitary H.E, ((e1 z : ℂˣ) : ℂ) = ∏ᶠ τ : R.Psi, (H.emb (τ : R.GG) (z : H.E))⁻¹) ∧ (∀ N L, rel N L L = 1) ∧ (∀ N L L' L'', rel N L L' * rel N L' L'' = rel N L L'') ∧ ∀ N (L L' : SDLat H.E N) (γ : Matrix.unitaryGroup (Fin N) H.E), L'.1 = SDLat.smulLat (γ : Matrix (Fin N) (Fin N) H.E) L.1 → rel N L L' = QuotientGroup.mk (e1 ⟨(γ : Matrix (Fin N) (Fin N) H.E).det, Matrix.det_of_mem_unitary γ.2⟩) := by
  intro R H
  letI := H.cmStar
  letI : Fintype (R.Psi) := Fintype.ofFinite _
  let e1 : unitary H.E →* ℂˣ := invProd fun τ : R.Psi => H.emb (τ : R.GG)
  have he1 : ∀ z : unitary H.E, ((e1 z : ℂˣ) : ℂ) =
      ∏ τ : R.Psi, (H.emb (τ : R.GG) (z : H.E))⁻¹ := invProd_coe _
  have hφ : ∀ N, ∃ φ : SDLat H.E N → ℂˣ,
      ∀ (L L' : SDLat H.E N) (γ : Matrix.unitaryGroup (Fin N) H.E),
        L'.1 = SDLat.smulLat (γ : Matrix (Fin N) (Fin N) H.E) L.1 →
          φ L' = (e1.comp (detU H.E N)) γ * φ L := by
    intro N
    refine exists_potential
      (fun (γ : Matrix.unitaryGroup (Fin N) H.E) L =>
        SDLat.smulLat (γ : Matrix (Fin N) (Fin N) H.E) L)
      (fun m => smulLat_one m) (fun g h m => smulLat_mul _ _ m)
      (fun L : SDLat H.E N => L.1) _ ?_
    intro L γ hγ
    apply Units.ext
    rw [MonoidHom.comp_apply, he1]
    change ∏ τ : R.Psi, (H.emb (τ : R.GG) (γ : Matrix (Fin N) (Fin N) H.E).det)⁻¹ = 1
    rw [Finset.prod_inv_distrib, prod_emb_eq_one H _ (pow_eq_one_of_unitary H _
      (Matrix.det_of_mem_unitary γ.2)
      (GlobalTheory.Mem.StabDet.isIntegral_det L.1 L.2.1 L.2.2.1 _ fun v hv => ?_)), inv_one]
    rw [hγ]
    exact ⟨v, hv, by simp⟩
  choose φ hφ using hφ
  refine ⟨e1, fun N L L' => QuotientGroup.mk (φ N L' / φ N L), fun z => ?_, fun N L => ?_,
    fun N L L' L'' => ?_, fun N L L' γ hγ => ?_⟩
  · rw [he1, finprod_eq_prod_of_fintype]
  · simp
  · rw [← QuotientGroup.mk_mul, mul_comm, div_mul_div_cancel]
  · show QuotientGroup.mk (φ N L' / φ N L) = _
    rw [hφ N L L' γ hγ, mul_div_cancel_right]
    rfl
end GlobalTheory.MemberDetLaws
