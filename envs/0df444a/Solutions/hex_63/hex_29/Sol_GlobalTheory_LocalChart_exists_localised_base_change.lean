-- Prove2me | solution 1 for GlobalTheory.LocalChart.exists_localised_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:01.364489+00:00
-- url     : https://prove2.me/submissions/f063057a-3d68-4e5d-bfd5-94662d4c21e5

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_45.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorDomainBirationalStatement
import Definitions.hex_54.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorResidueUnramifiedFiniteStatement
import Definitions.hex_b4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationMaximalIdealMapStatement
import Definitions.hex_9f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationResidueFiniteUnramStatement
import Definitions.hex_b0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueCompFormalCompletion
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_11.hex_68.Thm_GlobalTheory_T_localization_maximal_ideal_map
import Theorems.hex_e2.hex_8f.Thm_GlobalTheory_T_localization_residue_finite_unram
import Theorems.hex_aa.hex_ba.Thm_GlobalTheory_T_tensor_domain_birational
import Theorems.hex_fc.hex_85.Thm_GlobalTheory_T_tensor_residue_unramified_finite
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e4.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Out_InhTate_map_map
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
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
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.LocalChart
namespace GlobalTheory.LocalChart
theorem _root_.solution : ∀ (A B R : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [CommRing B] [IsDomain B] [IsLocalRing B] [CommRing R] [IsDomain R] [IsLocalRing R] (f : A →+* B) (g : A →+* R), IsNoetherianRing A → IsNoetherianRing R → Algebra.EssFiniteType ℤ B → IsLocalHom f → Function.Injective f → (∀ b : B, ∃ a s : A, f s ≠ 0 ∧ f s * b = f a) → IsLocalHom g → GlobalTheory.Toroidal.IsEtaleCompletion g → ((IsLocalRing.residue R).comp g).FormallyUnramified → ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : IsLocalRing C) (φ : R →+* C) (ψ : B →+* C), IsNoetherianRing C ∧ IsLocalHom φ ∧ Function.Injective φ ∧ IsLocalHom ψ ∧ Function.Injective ψ ∧ ψ.Flat ∧ (IsLocalRing.maximalIdeal B).map ψ = IsLocalRing.maximalIdeal C ∧ ((IsLocalRing.residue C).comp ψ).Finite ∧ ((IsLocalRing.residue C).comp ψ).FormallyUnramified ∧ ψ.comp f = φ.comp g := by
  intro A B R _ _ _ _ _ _ _ _ _ f g hA hR hB hfl hfi hbir hgl hEt hFU
  obtain ⟨hflat, hmax, hfin⟩ := hEt
  letI := f.toAlgebra
  letI := g.toAlgebra
  haveI : Module.Flat A R := hflat
  haveI : IsLocalHom (algebraMap A R) := hgl
  haveI : IsLocalHom (algebraMap A B) := hfl
  haveI : Module.FaithfullyFlat A R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨hdom, hinjR⟩ := GlobalTheory.T.tensor_domain_birational A B R hfi hbir
  haveI := hdom
  haveI : Algebra.EssFiniteType A B := Algebra.EssFiniteType.of_comp ℤ A B
  haveI : IsNoetherianRing (B ⊗[A] R) :=
    haveI := Algebra.EssFiniteType.isNoetherianRing R (R ⊗[A] B)
    isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm A R B).toRingEquiv
  have hne : (maximalIdeal B).map (algebraMap B (B ⊗[A] R)) ≠ ⊤ := by
    intro h
    have := Ideal.comap_map_eq_self_of_faithfullyFlat (B := B ⊗[A] R) (maximalIdeal B)
    rw [h, Ideal.comap_top] at this
    exact (maximalIdeal.isMaximal B).ne_top this.symm
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hne
  set C := Localization.AtPrime q
  have hJ : (maximalIdeal R).map (Algebra.TensorProduct.includeRight : R →ₐ[A] B ⊗[A] R) ≤ (maximalIdeal B).map (algebraMap B (B ⊗[A] R)) := by
    rw [← hmax, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro a ha
    have e : (Algebra.TensorProduct.includeRight : R →ₐ[A] B ⊗[A] R) (g a) = algebraMap B (B ⊗[A] R) (f a) :=
      ((Algebra.TensorProduct.includeRight : R →ₐ[A] B ⊗[A] R).commutes a).trans
        ((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] R).commutes a).symm
    simp only [Ideal.mem_comap]
    rw [e]
    exact Ideal.mem_map_of_mem _ (map_nonunit f a ha)
  obtain ⟨hFU1, hFin1⟩ := GlobalTheory.T.tensor_residue_unramified_finite A B R hfin hFU
  have e1 := GlobalTheory.T.localization_maximal_ideal_map B (B ⊗[A] R) _ q hJ hle hFU1 hFin1
  obtain ⟨e2, e3⟩ := GlobalTheory.T.localization_residue_finite_unram B (B ⊗[A] R) _ q (hJ.trans hle) hFU1 hFin1
  refine ⟨C, inferInstance, inferInstance, inferInstance, (algebraMap (B ⊗[A] R) C).comp (Algebra.TensorProduct.includeRight : R →ₐ[A] B ⊗[A] R).toRingHom, (algebraMap (B ⊗[A] R) C).comp (algebraMap B (B ⊗[A] R)), inferInstance, ?_, ?_, ?_, ?_, ?_, e1, e2, e3, ?_⟩
  · refine ((local_hom_TFAE _).out 0 2).2 ?_
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_map]
    exact Ideal.map_mono (le_trans (hmax ▸ hJ) hle)
  · exact (IsLocalization.injective C q.primeCompl_le_nonZeroDivisors).comp hinjR
  · refine ((local_hom_TFAE _).out 0 2).2 ?_
    rw [e1]
  · refine (IsLocalization.injective C q.primeCompl_le_nonZeroDivisors).comp ?_
    show Function.Injective (algebraMap B (B ⊗[A] R))
    rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker, ← Ideal.map_bot (f := algebraMap B (B ⊗[A] R))]
    exact Ideal.comap_map_eq_self_of_faithfullyFlat _
  · exact RingHom.Flat.comp ((RingHom.flat_algebraMap_iff).2 (Module.Flat.baseChange A B R)) ((RingHom.flat_algebraMap_iff).2 (IsLocalization.flat C q.primeCompl))
  · ext a
    simp only [RingHom.comp_apply]
    congr 1
    exact ((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] R).commutes a).trans
        ((Algebra.TensorProduct.includeRight : R →ₐ[A] B ⊗[A] R).commutes a).symm
end GlobalTheory.LocalChart
