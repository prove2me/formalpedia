-- Prove2me | solution 2 for GlobalTheory.TensorNormal.localization_tensor_normal_of_charZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:21:11.14378+00:00
-- url     : https://prove2.me/submissions/cc34bb7e-8b13-4111-89d9-20283e9c341f

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_a3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DomainIntegrallyClosedOfCompletionStatement
import Definitions.hex_ab.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionNormalOfUnramifiedStatement
import Definitions.hex_c1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorLocalizationNoetherianStatement
import Definitions.hex_7c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalDomainValuationDominatedStatement
import Definitions.hex_26.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorPrimeContractionMaximalStatement
import Definitions.hex_9a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorLocalizationNormalDomainStatement
import Definitions.hex_9d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationTensorNormalOfCharZero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_05.hex_e2.Thm_GlobalTheory_T_completion_normal_of_unramified
import Theorems.hex_93.hex_59.Thm_GlobalTheory_T_domain_integrally_closed_of_completion
import Theorems.hex_89.hex_84.Thm_GlobalTheory_T_exists_local_domain_valuation_dominated
import Theorems.hex_73.hex_d7.Thm_GlobalTheory_T_tensor_localization_noetherian
import Theorems.hex_da.hex_05.Thm_GlobalTheory_T_tensor_localization_normal_domain
import Theorems.hex_c5.hex_97.Thm_GlobalTheory_T_tensor_prime_contraction_maximal
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
set_option maxHeartbeats 1000000
namespace GlobalTheory.TensorNormal
theorem _root_.solution : ∀ (A C R : Type) [CommRing A] [IsLocalRing A] [Algebra.EssFiniteType ℤ A] [CommRing C] [Algebra A C] [Algebra.EssFiniteType A C] [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra A R], (∀ (P : Ideal C) [P.IsPrime], IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P) ∧ CharZero (Localization.AtPrime P)) → IsEtaleCompletion (algebraMap A R) → ((residue R).comp (algebraMap A R)).FormallyUnramified → ∀ (Q : Ideal (TensorProduct A C R)) [Q.IsPrime], IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) ∧ IsNoetherianRing (Localization.AtPrime Q) := by
  intro A C R _ _ _ _ _ _ _ _ _ _ hC hEt hFU Q _
  have hnoeth : IsNoetherianRing (Localization.AtPrime Q) := by
    haveI : IsNoetherianRing (R ⊗[A] C) := Algebra.EssFiniteType.isNoetherianRing R (R ⊗[A] C)
    haveI : IsNoetherianRing (C ⊗[A] R) :=
      isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm A R C).toRingEquiv
    infer_instance
  suffices h : IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) from
    ⟨h.1, h.2, hnoeth⟩
  obtain ⟨Q', _, hQ'm, htr⟩ := GlobalTheory.T.tensor_prime_contraction_maximal A C R Q
  set P := Q.comap (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] R) with hP
  set B := Localization.AtPrime P
  obtain ⟨hBd, hBi, hBc⟩ := hC P
  haveI := hBd; haveI := hBi; haveI := hBc
  haveI : Algebra.EssFiniteType C B := .of_isLocalization B P.primeCompl
  haveI : Algebra.EssFiniteType A B := .comp A C B
  set W' := Localization.AtPrime Q'
  let k := ResidueField W'
  let φ : B →+* k := (residue W').comp ((algebraMap (B ⊗[A] R) W').comp
    (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] R).toRingHom)
  let ρ : R →+* k := (residue W').comp ((algebraMap (B ⊗[A] R) W').comp
    (Algebra.TensorProduct.includeRight : R →ₐ[A] B ⊗[A] R).toRingHom)
  obtain ⟨V, hV, hVloc⟩ := IsLocalRing.exists_factor_valuationRing ρ
  have hker : RingHom.ker φ = maximalIdeal B := by
    ext b
    rw [RingHom.mem_ker, ← hQ'm, Ideal.mem_comap]
    change residue W' (algebraMap _ W' ((Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] R) b)) = 0 ↔ _
    rw [residue_eq_zero_iff]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff W' Q' _
  have hφρ : ∀ a : A, φ (algebraMap A B a) = ρ (algebraMap A R a) := fun a => by
    simp only [φ, ρ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  have ha1 : ∀ a : A, V.valuation (φ (algebraMap A B a)) ≤ 1 := fun a => by
    rw [hφρ, ValuationSubring.valuation_le_one_iff]; exact hV _
  have ha2 : ∀ a ∈ maximalIdeal A, V.valuation (φ (algebraMap A B a)) < 1 := fun a ha => by
    have hR : algebraMap A R a ∈ maximalIdeal R := hEt.2.1 ▸ Ideal.mem_map_of_mem _ ha
    have hm : ρ.codRestrict V.toSubring hV (algebraMap A R a) ∈ maximalIdeal V := fun hu =>
      hR (IsUnit.of_map (ρ.codRestrict V.toSubring hV) _ hu)
    rw [hφρ]
    exact (ValuationSubring.valuation_lt_one_iff V _).1 hm
  obtain ⟨D, _, _, _, _, ι, hDi, hDe, hinj, hv1, hvm, hsurj⟩ := GlobalTheory.T.exists_local_domain_valuation_dominated A B k φ V hker ha1 ha2
  haveI := hDi; haveI := hDe
  haveI : CharZero D := ⟨fun m n h => Nat.cast_injective (R := B) (by simpa using congrArg ι h)⟩
  haveI : Algebra.EssFiniteType ℤ D := .comp ℤ A D
  have hunit1 : ∀ d : D, IsUnit d → V.valuation (φ (ι d)) = 1 := fun d hd => by
    obtain ⟨u, rfl⟩ := hd
    have h1 := hv1 u
    have h2 := hv1 ↑u⁻¹
    have h3 : V.valuation (φ (ι u)) * V.valuation (φ (ι ↑u⁻¹)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one, map_one]
    exact le_antisymm h1 (by
      by_contra hlt
      push_neg at hlt
      have := mul_lt_one_of_lt_of_le hlt h2
      rw [h3] at this
      exact lt_irrefl _ this)
  haveI : IsLocalHom (algebraMap A D) := ⟨fun a ha => by
    by_contra hna
    have hv := hunit1 _ ha
    rw [AlgHom.commutes] at hv
    exact (ha2 a ((mem_maximalIdeal a).2 hna)).ne hv⟩
  let ψ : D ⊗[A] R →ₐ[A] W' := (IsScalarTower.toAlgHom A (B ⊗[A] R) W').comp
    (Algebra.TensorProduct.map ι (AlgHom.id A R))
  let θ : D ⊗[A] R →+* k := (residue W').comp ψ.toRingHom
  have hθt : ∀ (d : D) (r : R), θ (d ⊗ₜ r) = φ (ι d) * ρ r := fun d r => by
    simp only [θ, φ, ρ, ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.coe_toAlgHom',
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hθt1 : ∀ d : D, θ (d ⊗ₜ[A] (1 : R)) = φ (ι d) := fun d => by
    simp only [θ, φ, ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.coe_toAlgHom',
      Algebra.TensorProduct.includeLeft_apply]
  have hθ0 : ∀ x, θ x = residue W' (algebraMap (B ⊗[A] R) W' (Algebra.TensorProduct.map ι (AlgHom.id A R) x)) :=
    fun x => rfl
  clear_value θ
  have hθV : ∀ x, θ x ∈ V := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simpa using V.zero_mem
    | tmul d r => rw [hθt]; exact V.mul_mem _ _ ((ValuationSubring.valuation_le_one_iff V _).1 (hv1 d)) (hV r)
    | add x y hx hy => rw [map_add]; exact V.add_mem _ _ hx hy
  let θV : D ⊗[A] R →+* V := θ.codRestrict V.toSubring hθV
  let q : Ideal (D ⊗[A] R) := (maximalIdeal V).comap θV
  have hmq : ∀ d ∈ maximalIdeal D, d ⊗ₜ[A] (1 : R) ∈ q := by
    intro d hd
    rw [Ideal.mem_comap]
    refine (ValuationSubring.valuation_lt_one_iff V _).2 ?_
    have e2 := hθt1 d
    have e : ((θV (d ⊗ₜ[A] (1 : R)) : V) : k) = θ (d ⊗ₜ[A] (1 : R)) := rfl
    exact (congrArg V.valuation (e.trans e2)).trans_lt (hvm d hd)
  have hQq : Q'.comap (Algebra.TensorProduct.map ι (AlgHom.id A R)) ≤ q := by
    intro x hx
    have h0 : θ x = 0 := by
      rw [hθ0, residue_eq_zero_iff]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff W' Q' _).2 hx
    show θV x ∈ maximalIdeal V
    have : θV x = 0 := Subtype.ext h0
    rw [this]; exact zero_mem _
  obtain ⟨hTn, hTl, hTf, hTm, hTfin, hTfu⟩ := GlobalTheory.T.tensor_localization_noetherian A D R hEt hFU q hmq
  obtain ⟨c1, c2⟩ := GlobalTheory.T.completion_normal_of_unramified D (Localization.AtPrime q) _ hTn hTl hTf hTm hTfin hTfu
  haveI := hTn
  obtain ⟨t1, t2⟩ := GlobalTheory.T.domain_integrally_closed_of_completion _ c1 c2
  obtain ⟨w1, w2⟩ := GlobalTheory.T.tensor_localization_normal_domain A B D R ι hinj hsurj Q' q hQq t1 t2
  exact htr w1 w2
end GlobalTheory.TensorNormal
