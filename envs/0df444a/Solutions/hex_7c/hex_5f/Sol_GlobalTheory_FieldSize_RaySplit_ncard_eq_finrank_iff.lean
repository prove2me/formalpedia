-- Prove2me | solution 1 for GlobalTheory.FieldSize.RaySplit.ncard_eq_finrank_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:58:18.167125+00:00
-- url     : https://prove2.me/submissions/300a7957-02c3-4177-bd1e-21d097441281

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_01.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardEqIffStabilizer
import Theorems.hex_fa.hex_01.Thm_GlobalTheory_FieldSize_RaySplit_ncard_eq_primesOver
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_02.hex_ea.Thm_GlobalTheory_NT_heckeVal_of_unramIn
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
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


section
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FieldSize.RaySplit
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize GlobalTheory.NT
open scoped IntermediateField Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
set_option autoImplicit false in
open NumberField IsDedekindDomain Polynomial in
open scoped IntermediateField Pointwise in
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] in
private theorem ncard_primesOver_eq_finrank_iff_frob_eq_one {F R : Type} [Field F]
    [NumberField F] [Field R] [NumberField R] [Algebra F R] [IsGalois F R]
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hu : _root_.GlobalTheory.NT.UnramIn R 𝔭) {σ : Gal(R/F)}
    (hσ : _root_.GlobalTheory.NT.IsFrob R 𝔭 σ) :
    (𝔭.asIdeal.primesOver (𝓞 R)).ncard = Module.finrank F R ↔ σ = 1 := by
  obtain ⟨P, hPp, hPo, hfrob⟩ := hσ
  haveI := hPp
  haveI := hPo
  have hPne : P ≠ ⊥ := by
    rintro rfl
    apply 𝔭.ne_bot
    rw [hPo.over, Ideal.under, Ideal.comap_bot_of_injective]
    exact FaithfulSMul.algebraMap_injective _ _
  haveI : P.IsMaximal := hPp.isMaximal hPne
  haveI : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  have he : 𝔭.asIdeal.ramificationIdxIn (𝓞 R) = 1 := by
    rw [← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(R/F)) 𝔭.asIdeal P]
    have hbot : Ideal.inertia Gal(R/F) P = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro τ hτ
      exact hu τ ⟨P, hPp, hPo, fun x => (AddSubgroup.mem_inertia.mp hτ) x⟩
    rw [hbot, Subgroup.card_bot]
  have hf : 𝔭.asIdeal.inertiaDegIn (𝓞 R) = Module.finrank (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 R ⧸ P) := by
    rw [Ideal.inertiaDegIn_eq_inertiaDeg 𝔭.asIdeal P Gal(R/F), ← Ideal.inertiaDeg_eq_inertiaDeg' 𝔭.asIdeal P,
      Ideal.inertiaDeg'_algebraMap]
  have hcount :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn 𝔭.asIdeal (𝓞 R) Gal(R/F)
  rw [he, one_mul, hf, IsGalois.card_aut_eq_finrank] at hcount
  have hdeg : 0 < Module.finrank F R := Module.finrank_pos
  letI : Field (𝓞 F ⧸ 𝔭.asIdeal) := Ideal.Quotient.field _
  letI : Field (𝓞 R ⧸ P) := Ideal.Quotient.field _
  letI : Fintype (𝓞 F ⧸ 𝔭.asIdeal) := Fintype.ofFinite _
  letI : Fintype (𝓞 R ⧸ P) := Fintype.ofFinite _
  have hq : Ideal.absNorm 𝔭.asIdeal = Fintype.card (𝓞 F ⧸ 𝔭.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hcard : Fintype.card (𝓞 R ⧸ P) =
      Fintype.card (𝓞 F ⧸ 𝔭.asIdeal) ^ Module.finrank (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 R ⧸ P) :=
    Module.card_eq_pow_finrank
  have hq1 : 1 < Fintype.card (𝓞 F ⧸ 𝔭.asIdeal) := Fintype.one_lt_card
  have hsplit : (𝔭.asIdeal.primesOver (𝓞 R)).ncard = Module.finrank F R ↔
      Module.finrank (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 R ⧸ P) = 1 := by
    constructor
    · intro h
      rw [h] at hcount
      exact Nat.eq_of_mul_eq_mul_left hdeg (hcount.trans (mul_one _).symm)
    · intro h
      rw [h, mul_one] at hcount
      exact hcount
  rw [hsplit]
  constructor
  · intro h1
    have hcq : Fintype.card (𝓞 R ⧸ P) = Fintype.card (𝓞 F ⧸ 𝔭.asIdeal) := by
      rw [hcard, h1, pow_one]
    apply hu σ
    refine ⟨P, hPp, hPo, fun x => ?_⟩
    have hxq : x ^ Ideal.absNorm 𝔭.asIdeal - x ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero, hq, ← hcq]
      exact FiniteField.pow_card _
    have hsum := P.add_mem (hfrob x) hxq
    rwa [sub_add_sub_cancel] at hsum
  · intro h1
    subst h1
    have hall : ∀ y : 𝓞 R ⧸ P, y ^ Fintype.card (𝓞 F ⧸ 𝔭.asIdeal) = y := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hx := hfrob x
      rw [one_smul, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero, hq] at hx
      exact hx.symm
    have hroots := Polynomial.card_le_degree_of_subset_roots
      (p := (X ^ Fintype.card (𝓞 F ⧸ 𝔭.asIdeal) - X : (𝓞 R ⧸ P)[X])) (Z := Finset.univ)
      (fun y _ => by
        rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hq1)]
        simp [hall y])
    rw [Finset.card_univ, FiniteField.X_pow_card_sub_X_natDegree_eq _ hq1, hcard] at hroots
    have hle := (Nat.pow_le_pow_iff_right hq1).mp (hroots.trans (pow_one _).symm.le)
    have hpos : 0 < Module.finrank (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 R ⧸ P) := by
      rcases Nat.eq_zero_or_pos (Module.finrank (𝓞 F ⧸ 𝔭.asIdeal) (𝓞 R ⧸ P)) with h0 | h0
      · rw [h0, mul_zero] at hcount
        omega
      · exact h0
    omega
set_option autoImplicit false in
open NumberField IsDedekindDomain Polynomial in
open scoped IntermediateField Pointwise in
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] in
private theorem eq_one_iff_forall_char_eq_one_of_finite_commutative {G : Type} [Group G] [Finite G]
    [IsMulCommutative G] (σ : G) : σ = 1 ↔ ∀ χ : G →* ℂˣ, χ σ = 1 := by
  refine ⟨fun h χ => by rw [h, map_one], fun h => ?_⟩
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := mul_comm' }
  by_contra hσ
  haveI : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hσ
  exact hχ (h χ)
set_option autoImplicit false in
open NumberField IsDedekindDomain Polynomial in
open scoped IntermediateField Pointwise in
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] in
private theorem heckeIdeal_asIdeal_eq_heckeVal {F R : Type} [Field F] [NumberField F]
    [Field R] [NumberField R] [Algebra F R] (χ : Gal(R/F) →* ℂˣ) (𝔭 : HeightOneSpectrum (𝓞 F)) :
    _root_.GlobalTheory.NT.heckeIdeal R χ 𝔭.asIdeal = _root_.GlobalTheory.NT.heckeVal R χ 𝔭 := by
  unfold _root_.GlobalTheory.NT.heckeIdeal
  have hirr : ∀ 𝔮 : HeightOneSpectrum (𝓞 F), Irreducible (Associates.mk 𝔮.asIdeal) := fun 𝔮 =>
    Associates.irreducible_mk.mpr (Ideal.prime_of_isPrime 𝔮.ne_bot 𝔮.isPrime).irreducible
  rw [finprod_eq_single _ 𝔭]
  · rw [Associates.count_self (hirr 𝔭), pow_one]
  · intro 𝔮 h𝔮
    rw [Associates.count_eq_zero_of_ne (hirr 𝔮) (hirr 𝔭), pow_zero]
    intro h
    exact h𝔮 (HeightOneSpectrum.ext (associated_iff_eq.mp (Associates.mk_eq_mk_iff_associated.mp h)))
set_option autoImplicit false in
open NumberField IsDedekindDomain Polynomial in
open scoped IntermediateField Pointwise in
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] in
private theorem false_of_ringHom_real_of_isTotallyComplex {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]
    (φ : F →+* ℝ) : False := by
  have h := IsTotallyComplex.isComplex (InfinitePlace.mk ((algebraMap ℝ ℂ).comp φ))
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_mk_iff] at h
  apply h
  rw [ComplexEmbedding.isReal_iff]
  ext x
  simp [ComplexEmbedding.conjugate_coe_eq]
end GlobalTheory.FieldSize.RaySplit
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.RaySplit
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize GlobalTheory.NT
open scoped IntermediateField Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open scoped IntermediateField Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace GlobalTheory.FieldSize.RaySplit
namespace _root_.GlobalTheory.FieldSize.RaySplit
theorem _root_.solution : ∀ (K R : Type) [Field K] [NumberField K] [IsTotallyComplex K] [Field R] [NumberField R]
    [Algebra K R] [IsAbelianGalois K R] (n : ℕ), 0 < n → _root_.GlobalTheory.FieldSize.IsRay R (Ideal.span {(n : 𝓞 K)}) →
    ∀ 𝔭 : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∉ 𝔭.asIdeal →
      ({Q : HeightOneSpectrum (𝓞 R) | Q.asIdeal.comap (algebraMap (𝓞 K) (𝓞 R)) = 𝔭.asIdeal}.ncard = Module.finrank K R ↔
        ∃ π : 𝓞 K, 𝔭.asIdeal = Ideal.span {π} ∧ π - 1 ∈ Ideal.span {(n : 𝓞 K)}) := by
  intro K R _ _ _ _ _ _ _ n _ hray 𝔭 hn𝔭
  obtain ⟨hunr, -, hart⟩ := hray
  have hnot : ¬ 𝔭.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by
    rw [Ideal.dvd_span_singleton]
    exact hn𝔭
  have hcop : IsCoprime 𝔭.asIdeal (Ideal.span {(n : 𝓞 K)}) := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    have heq := 𝔭.isMaximal.eq_of_le h le_sup_left
    apply hn𝔭
    rw [heq]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hu := hunr 𝔭 hnot
  obtain ⟨σ, hσ⟩ := _root_.GlobalTheory.NT.exists_isFrob R 𝔭
  rw [_root_.GlobalTheory.FieldSize.RaySplit.ncard_eq_primesOver,
    ncard_primesOver_eq_finrank_iff_frob_eq_one hu hσ]
  have hchar : σ = 1 ↔
      ∀ χ : Gal(R/K) →* ℂˣ, _root_.GlobalTheory.NT.heckeIdeal R χ 𝔭.asIdeal = 1 := by
    refine (eq_one_iff_forall_char_eq_one_of_finite_commutative σ).trans (forall_congr' fun χ => ?_)
    rw [heckeIdeal_asIdeal_eq_heckeVal, _root_.GlobalTheory.NT.heckeVal_of_unramIn R χ hu hσ,
      Units.val_eq_one]
  rw [hchar, hart 𝔭.asIdeal 𝔭.ne_bot hcop]
  constructor
  · rintro ⟨α, β, ⟨-, hβ, -, hβcop, hαβ, -⟩, hI⟩
    have hdvd : β ∣ α := by
      rw [← Ideal.span_singleton_le_span_singleton, ← hI]
      exact Submodule.mul_le.mpr fun a _ b hb => Ideal.mul_mem_left _ a hb
    obtain ⟨π, rfl⟩ := hdvd
    refine ⟨π, ?_, ?_⟩
    · have hβ0 : Ideal.span {β} ≠ 0 := by
        rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      apply mul_right_cancel₀ hβ0
      rw [hI, ← Ideal.span_singleton_mul_span_singleton, mul_comm]
    · rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hβcop
      obtain ⟨u, hu', v, hv, huv⟩ := hβcop
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hu'
      have key : π - 1 = c * (β * π - β) + (π - 1) * v := by
        linear_combination (1 - π) * huv
      rw [key]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hαβ) (Ideal.mul_mem_left _ _ hv)
  · rintro ⟨π, hπ, hπ1⟩
    refine ⟨π, 1, ⟨?_, one_ne_zero, ?_, ?_, hπ1, fun φ => (false_of_ringHom_real_of_isTotallyComplex φ).elim⟩, ?_⟩
    · rintro rfl
      exact 𝔭.ne_bot (hπ.trans (Ideal.span_singleton_eq_bot.mpr rfl))
    · rw [← hπ]
      exact hcop
    · rw [Ideal.span_singleton_one, Ideal.isCoprime_iff_sup_eq]
      exact top_sup_eq _
    · rw [Ideal.span_singleton_one, Ideal.mul_top, hπ]
end _root_.GlobalTheory.FieldSize.RaySplit
end GlobalTheory.FieldSize.RaySplit
