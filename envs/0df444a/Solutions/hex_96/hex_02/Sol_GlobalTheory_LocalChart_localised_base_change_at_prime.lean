-- Prove2me | solution 1 for GlobalTheory.LocalChart.localised_base_change_at_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:25.968643+00:00
-- url     : https://prove2.me/submissions/17419a48-8f8b-4e75-8fa4-802a40139b92

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_65.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorResidueUnramifiedFinite
import Definitions.hex_75.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationMaximalIdealMap
import Definitions.hex_e1.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationResidueFiniteUnram
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorLocalizationNoetherian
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
import Theorems.hex_bb.hex_09.Thm_GlobalTheory_residue_atMaximal_finite_formallyUnramified
import Theorems.hex_80.hex_d9.Thm_GlobalTheory_tensor_quot_maximalIdeal_finite_formallyUnramified
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open IsLocalRing GlobalTheory.Toroidal TensorProduct
open GlobalTheory GlobalTheory.LocalChart
namespace GlobalTheory.LocalChart
theorem _root_.solution : ∀ (A D R : Type) [CommRing A] [IsLocalRing A] [CommRing D] [IsLocalRing D] [Algebra A D] [IsLocalHom (algebraMap A D)] [Algebra.EssFiniteType A D] [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra A R], IsEtaleCompletion (algebraMap A R) → ((residue R).comp (algebraMap A R)).FormallyUnramified → ∀ (q : Ideal (D ⊗[A] R)) [q.IsPrime], (∀ d ∈ maximalIdeal D, d ⊗ₜ[A] (1 : R) ∈ q) → IsNoetherianRing (Localization.AtPrime q) ∧ IsLocalHom ((algebraMap (D ⊗[A] R) (Localization.AtPrime q)).comp (algebraMap D (D ⊗[A] R))) ∧ ((algebraMap (D ⊗[A] R) (Localization.AtPrime q)).comp (algebraMap D (D ⊗[A] R))).Flat ∧ (maximalIdeal D).map ((algebraMap (D ⊗[A] R) (Localization.AtPrime q)).comp (algebraMap D (D ⊗[A] R))) = maximalIdeal (Localization.AtPrime q) ∧ ((residue (Localization.AtPrime q)).comp ((algebraMap (D ⊗[A] R) (Localization.AtPrime q)).comp (algebraMap D (D ⊗[A] R)))).Finite ∧ ((residue (Localization.AtPrime q)).comp ((algebraMap (D ⊗[A] R) (Localization.AtPrime q)).comp (algebraMap D (D ⊗[A] R)))).FormallyUnramified := by
  intro A D R _ _ _ _ _ _ _ _ _ _ _ hEt hFU q _ hq
  obtain ⟨hflat, hmax, hfin⟩ := hEt
  haveI : Module.Flat A R := RingHom.flat_algebraMap_iff.1 hflat
  haveI : IsNoetherianRing (D ⊗[A] R) :=
    haveI := Algebra.EssFiniteType.isNoetherianRing R (R ⊗[A] D)
    isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm A R D).toRingEquiv
  set J := (maximalIdeal R).map (Algebra.TensorProduct.includeRight : R →ₐ[A] D ⊗[A] R)
  have hJ : J ≤ (maximalIdeal D).map (algebraMap D (D ⊗[A] R)) := by
    show (maximalIdeal R).map (Algebra.TensorProduct.includeRight : R →ₐ[A] D ⊗[A] R) ≤ _
    rw [← hmax, Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    intro a ha
    have e : (Algebra.TensorProduct.includeRight : R →ₐ[A] D ⊗[A] R) (algebraMap A R a) = algebraMap D (D ⊗[A] R) (algebraMap A D a) :=
      ((Algebra.TensorProduct.includeRight : R →ₐ[A] D ⊗[A] R).commutes a).trans
        ((Algebra.TensorProduct.includeLeft : D →ₐ[A] D ⊗[A] R).commutes a).symm
    simp only [Ideal.mem_comap]
    rw [e]
    exact Ideal.mem_map_of_mem _ (map_nonunit (algebraMap A D) a ha)
  have hle : (maximalIdeal D).map (algebraMap D (D ⊗[A] R)) ≤ q := by
    rw [Ideal.map_le_iff_le_comap]
    intro d hd
    rw [Ideal.mem_comap, Algebra.TensorProduct.algebraMap_apply]
    simpa using hq d hd
  obtain ⟨hFU1, hFin1⟩ := GlobalTheory.tensor_quot_maximalIdeal_finite_formallyUnramified A D R hfin hFU
  haveI hqm : q.IsMaximal := by
    have hJq : J ≤ q := hJ.trans hle
    haveI : Module.Finite D ((D ⊗[A] R) ⧸ J) := hFin1
    haveI : Module.Finite D ((D ⊗[A] R) ⧸ q) :=
      Module.Finite.of_surjective (Ideal.Quotient.factorₐ D hJq).toLinearMap (Ideal.Quotient.factor_surjective hJq)
    haveI : Algebra.IsIntegral D ((D ⊗[A] R) ⧸ q) := Algebra.IsIntegral.of_finite D _
    have hcomap : (⊥ : Ideal ((D ⊗[A] R) ⧸ q)).comap (algebraMap D ((D ⊗[A] R) ⧸ q)) = maximalIdeal D := by
      refine ((maximalIdeal.isMaximal D).eq_of_le ?_ ?_).symm
      · intro h
        have h1 : (1 : D) ∈ (⊥ : Ideal ((D ⊗[A] R) ⧸ q)).comap (algebraMap D ((D ⊗[A] R) ⧸ q)) := h ▸ Submodule.mem_top
        rw [Ideal.mem_comap, map_one, Ideal.mem_bot] at h1
        exact one_ne_zero h1
      · intro d hd
        rw [Ideal.mem_comap, Ideal.mem_bot, IsScalarTower.algebraMap_apply D (D ⊗[A] R) ((D ⊗[A] R) ⧸ q), Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
        exact hle (Ideal.mem_map_of_mem _ hd)
    haveI : (⊥ : Ideal ((D ⊗[A] R) ⧸ q)).IsPrime := Ideal.bot_prime
    have hbot : (⊥ : Ideal ((D ⊗[A] R) ⧸ q)).IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := D) _ (hcomap ▸ maximalIdeal.isMaximal D)
    exact Ideal.Quotient.maximal_of_isField q (Ring.isField_iff_maximal_bot.mpr hbot)
  have e1 := GlobalTheory.map_maximalIdeal_localization_eq_of_formallyUnramified_quotient D (D ⊗[A] R) J q hJ hle hFU1 hFin1
  obtain ⟨e2, e3⟩ := GlobalTheory.residue_atMaximal_finite_formallyUnramified D (D ⊗[A] R) J q (hJ.trans hle) hFU1 hFin1
  refine ⟨IsLocalization.isNoetherianRing q.primeCompl _ inferInstance, ?_, ?_, e1, e2, e3⟩
  · refine ((local_hom_TFAE _).out 0 2).2 ?_
    rw [e1]
  · exact RingHom.Flat.comp ((RingHom.flat_algebraMap_iff).2 (Module.Flat.baseChange A D R)) ((RingHom.flat_algebraMap_iff).2 (IsLocalization.flat (Localization.AtPrime q) q.primeCompl))
end GlobalTheory.LocalChart
