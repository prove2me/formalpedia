-- Prove2me | solution 1 for GlobalTheory.Bauer.finrank_le_one_of_generate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:22.855584+00:00
-- url     : https://prove2.me/submissions/e8e7e391-21ce-45bd-9d97-86db7e872d89

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_10.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NumberFieldPrimeZetaSumAddLogIsBigO
import Definitions.hex_83.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableInvAbsNormPrimesOfNotPrimeNorm
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_Bauer_not_forall_two_liesOver
import Theorems.hex_89.hex_ee.Thm_GlobalTheory_Bauer_summable_finite_union_not_prime
import Theorems.hex_5b.hex_d2.Thm_GlobalTheory_Bauer_ncard_eq_finrank_iff
import Theorems.hex_2e.hex_df.Thm_GlobalTheory_Bauer_ef_eq_one_of_generate
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open Filter Topology Asymptotics
open scoped Pointwise
open GlobalTheory GlobalTheory.Bauer
namespace GlobalTheory.Bauer
theorem _root_.solution (K R M T : Type) [Field K] [NumberField K] [Field R]
    [NumberField R] [Field M] [NumberField M] [Field T] [NumberField T] [Algebra K R] [Algebra K M]
    [Algebra K T] [Algebra R T] [Algebra M T] [IsScalarTower K R T] [IsScalarTower K M T]
    [IsGalois K R]
    (hgen : ∀ (N : Type) [Field N] [Algebra K N] (φ ψ : T →ₐ[K] N),
      (∀ x : R, φ (algebraMap R T x) = ψ (algebraMap R T x)) →
      (∀ x : M, φ (algebraMap M T x) = ψ (algebraMap M T x)) → φ = ψ)
    (F : Set (HeightOneSpectrum (𝓞 K))) (hF : F.Finite)
    (h : ∀ p : HeightOneSpectrum (𝓞 K), p ∉ F → (Ideal.absNorm p.asIdeal).Prime →
      (p.asIdeal.primesOver (𝓞 R)).ncard = Module.finrank K R →
      (p.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank K M) :
    Module.finrank R T ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hS1 : ((fun v : HeightOneSpectrum (𝓞 R) => v.under (𝓞 K)) ⁻¹' F).Finite := by
    refine hF.preimage' fun p _ => ?_
    haveI := p.isMaximal
    refine Set.Finite.of_finite_image (f := HeightOneSpectrum.asIdeal)
      ((IsDedekindDomain.primesOver_finite p.asIdeal (𝓞 R)).subset ?_)
      (fun _ _ _ _ h => HeightOneSpectrum.ext h)
    rintro _ ⟨Q, rfl, rfl⟩
    exact ⟨Q.isPrime, ⟨rfl⟩⟩
  have hS2 : {v : HeightOneSpectrum (𝓞 R) | v.asIdeal ∣ differentIdeal (𝓞 K) (𝓞 R)}.Finite :=
    Ideal.finite_factors differentIdeal_ne_bot
  refine not_forall_two_liesOver R T _ (summable_finite_union_not_prime R _ (hS1.union hS2)) ?_
  intro v hv
  simp only [Set.mem_union, Set.mem_preimage, Set.mem_setOf_eq, not_or, not_not] at hv
  obtain ⟨⟨hvF, hvd⟩, hvp⟩ := hv
  haveI := v.isPrime
  set p : HeightOneSpectrum (𝓞 K) := v.under (𝓞 K) with hp
  haveI := p.isPrime
  haveI : v.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  haveI : Algebra.IsUnramifiedAt (𝓞 K) v.asIdeal := not_dvd_differentIdeal_iff.1 hvd
  have he : v.asIdeal.ramificationIdx (𝓞 K) = 1 := Ideal.ramificationIdx_eq_one _ _
  have hn := Ideal.absNorm_pow_inertiaDeg p.asIdeal v.asIdeal
  have hf : v.asIdeal.inertiaDeg (𝓞 K) = 1 := (hn ▸ hvp).eq_one_of_pow
  rw [hf, pow_one] at hn
  have hR : (p.asIdeal.primesOver (𝓞 R)).ncard = Module.finrank K R := by
    have := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p.asIdeal (𝓞 R)
      (R ≃ₐ[K] R)
    rwa [Ideal.ramificationIdxIn_eq_ramificationIdx _ v.asIdeal (R ≃ₐ[K] R),
      Ideal.inertiaDegIn_eq_inertiaDeg _ v.asIdeal (R ≃ₐ[K] R), he, hf, mul_one, mul_one,
      IsGalois.card_aut_eq_finrank] at this
  have hM := (ncard_eq_finrank_iff K M p).1 (h p hvF (hn ▸ hvp) hR)
  have hT : ∀ Q ∈ v.asIdeal.primesOver (𝓞 T),
      Q.ramificationIdx (𝓞 R) * Q.inertiaDeg (𝓞 R) = 1 := by
    rintro Q ⟨hQ, hQv⟩
    haveI : Q.LiesOver p.asIdeal := Ideal.LiesOver.trans Q v.asIdeal p.asIdeal
    have h1 := ef_eq_one_of_generate K R M T hgen Q
      (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q) (by rw [← hQv.over, he, hf])
      (hM _ ⟨inferInstance, inferInstance⟩)
    rwa [Ideal.ramificationIdx_tower v.asIdeal Q, Ideal.inertiaDeg_tower v.asIdeal Q, he, hf,
      one_mul, one_mul] at h1
  have hN : ∀ Q ∈ v.asIdeal.primesOver (𝓞 T), Ideal.absNorm Q = Ideal.absNorm v.asIdeal := by
    rintro Q hQ
    have h1 := Nat.eq_one_of_mul_eq_one_left (hT Q hQ)
    obtain ⟨_, _⟩ := hQ
    rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal Q, h1, pow_one]
  rw [← (ncard_eq_finrank_iff R T v).2 hT, Set.one_lt_ncard_iff_nontrivial_and_finite] at hlt
  obtain ⟨⟨Q, hQ, Q', hQ', hne⟩, -⟩ := hlt
  haveI := hQ.2
  haveI := hQ'.2
  exact ⟨⟨Q, hQ.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩,
    ⟨Q', hQ'.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q'⟩,
    fun e => hne (congrArg HeightOneSpectrum.asIdeal e), hQ.2, hQ'.2, hN Q hQ, hN Q' hQ'⟩
end GlobalTheory.Bauer
