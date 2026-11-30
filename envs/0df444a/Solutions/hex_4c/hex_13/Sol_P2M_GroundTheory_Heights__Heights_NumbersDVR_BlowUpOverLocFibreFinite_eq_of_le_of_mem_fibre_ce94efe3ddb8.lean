-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_eq_of_le_of_mem_fibre_ce94efe3ddb8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:02:46.5055+00:00
-- url     : https://prove2.me/submissions/4f22a7e0-148d-462d-b808-7bc5c9fd73fc

import Mathlib
import Definitions.hex_2e.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFamilyFiniteCut
import Definitions.hex_ac.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocRingIso
import Definitions.hex_9b.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpLocalChart
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
import Definitions.hex_52.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingIsLocal
import Definitions.hex_88.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingNoetherian
import Definitions.hex_49.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingDimLe
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_31.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocFibreFinite
import Theorems.hex_1d.hex_13.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_isAlgebraic_div_f9931d1726b9
import Theorems.hex_d8.hex_de.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_blowUpFrac_apply_5776f68d9064
import Theorems.hex_b8.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_blowUpFrac_X_none_04ef3c335a5c
import Theorems.hex_df.hex_06.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_blowUpFrac_X_some_dd27615947c4
import Theorems.hex_e9.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_blowUpFrac_C_e5d6bcecfb54
import Theorems.hex_23.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_blowUpLocRing_isLocal_0629024c2fc4
import Theorems.hex_03.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_isMultiHomog_prod_X_pow_562272eb5e8c
import Theorems.hex_88.hex_87.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_prod_X_pow_not_mem_790da492db35
import Theorems.hex_e9.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocFibreFinite_chartVal_of_homog_3a84afb7f6ec
import Theorems.hex_2c.hex_87.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpModel_full_8b291331d559
import Theorems.hex_bc.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimensionInequalityOneGenerator_full_2e439ceebee9
import Theorems.hex_cb.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimensionInequality_full_a7632a1120d1
import Theorems.hex_bc.hex_19.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HomLocRingMem_algebraMap_mk_ne_zero_c9b8b026c1a2
import Theorems.hex_bf.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PolynomialDimensionInequality_full_3cc0f9177f7f
import Theorems.hex_62.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ReesAlgebraDim_full_2e5d789dbb84
import Theorems.hex_6e.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_aeval_blowUpSubst_of_isMultiHomog_684e33079896
import Theorems.hex_ca.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_liftForm_0010deaac07c
import Theorems.hex_d6.hex_80.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_powMonomial_71414389f897
import Theorems.hex_16.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_liftForm_X_709b97b21fde
import Theorems.hex_f7.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_powMonomial_not_mem_390e62bd3aa2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocFibreFinite
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {J : Type} {R : Type u} [CommRing R]
variable [∀ k, Fintype (ι k)] [Fintype J]
set_option maxHeartbeats 1000000
namespace GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocFibreFinite
theorem _root_.solution (P W : Ideal (MRing ι R)) [P.IsPrime]
    (hN : IsNoetherianRing (homLocRing P W)) (hD : ringKrullDim (homLocRing P W) = 1)
    (hWp : W.IsPrime) (hPW : P ≤ W) (hWrel : IsRelevant W) (N : K → ℕ) (u : J → MRing ι R)
    (hu : ∀ j, IsMultiHomog (u j) N) (c : K → ℕ) (x : MRing ι R) (hx : IsMultiHomog x c) (hxP : x ∉ P)
    (hxW : x ∈ W) {Q₀ Q : Ideal (MRing (extIdx ι J) R)}
    (hQ₀ : Q₀.IsPrime ∧ IsMultiHomogIdeal Q₀ ∧ IsRelevant Q₀ ∧ blowUpOf P u ≤ Q₀ ∧
      Q₀.comap (liftForm (ι := ι) (J := J) (R := R)) = W)
    (hQ : Q.IsPrime ∧ IsMultiHomogIdeal Q ∧ IsRelevant Q ∧ blowUpOf P u ≤ Q ∧
      Q.comap (liftForm (ι := ι) (J := J) (R := R)) = W)
    (hle : Q₀ ≤ Q) : Q₀ = Q := by
  obtain ⟨hQ₀p, hQ₀h, hQ₀r, hQ₀le, hQ₀W⟩ := hQ₀
  obtain ⟨hQp, hQh, hQr, hQle, hQW⟩ := hQ
  haveI := hN
  by_contra hne
  choose e he using hQr
  have hL : ∀ f : MRing ι R, f ∉ P →
      algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (Ideal.Quotient.mk P f) ≠ 0 :=
    fun f hf => HomLocRingMem.algebraMap_mk_ne_zero P hf

  have hφne : ∀ {F : MRing (extIdx ι J) R} {b : Option K → ℕ}, IsMultiHomog F b → F ∉ blowUpOf P u →
      blowUpFrac P u F ≠ 0 := by
    intro F b hF hFn h0
    apply hFn
    rw [blowUpFrac_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h0
    rw [blowUpOf, RingHom.mem_ker, aeval_blowUpSubst_of_isMultiHomog P u hF, h0, map_zero, zero_mul]
  have hG : ∀ b : Option K → ℕ, IsMultiHomog (∏ o, (X ⟨o, e o⟩ : MRing (extIdx ι J) R) ^ b o) b :=
    fun b => isMultiHomog_prod_X_pow e b
  have hGQ : ∀ b : Option K → ℕ, (∏ o, (X ⟨o, e o⟩ : MRing (extIdx ι J) R) ^ b o) ∉ Q := prod_X_pow_not_mem hQp he
  have hφe : ∀ o, blowUpFrac P u (X ⟨o, e o⟩) ≠ 0 := fun o =>
    hφne (isWeightedHomogeneous_X R (blockWeight (extIdx ι J)) ⟨o, e o⟩) fun h => he o (hQle h)

  let B : Subalgebra (homLocRing P W) (FractionRing (MRing ι R ⧸ P)) :=
    Algebra.adjoin (homLocRing P W) (Set.range (chartCoord P u e))
  have hCA : ∀ r : R, blowUpFrac P u (C r) ∈ homLocRing P W := by
    intro r
    refine Subring.subset_closure ⟨0, C r, 1, isWeightedHomogeneous_C _ r, isWeightedHomogeneous_one R _,
      fun h => hWp.ne_top ((Ideal.eq_top_iff_one W).mpr h), ?_⟩
    rw [map_one, map_one, div_one, blowUpFrac_C]
  have hτB : ∀ F, chartVal P u e F ∈ B := by
    intro F
    refine MvPolynomial.induction_on (motive := fun F => chartVal P u e F ∈ B) F (fun r => ?_) (fun p q hp hq => ?_) (fun p v hp => ?_)
    · show eval₂ _ _ (C r) ∈ B
      rw [eval₂_C]
      exact Subalgebra.algebraMap_mem B (⟨_, hCA r⟩ : homLocRing P W)
    · show eval₂ _ _ (p + q) ∈ B
      rw [eval₂_add]
      exact add_mem hp hq
    · show eval₂ _ _ (p * X v) ∈ B
      rw [eval₂_mul, eval₂_X]
      exact mul_mem hp (Algebra.subset_adjoin ⟨v, rfl⟩)

  have hτD : ∀ {Q' : Ideal (MRing (extIdx ι J) R)}, Q' ≤ Q → ∀ {F : MRing (extIdx ι J) R} {b : Option K → ℕ},
      IsMultiHomog F b → chartVal P u e F ∈ blowUpLocRing P u Q' := fun hQ' F b hF =>
    Subring.subset_closure ⟨b, F, _, hF, hG b, fun h => hGQ b (hQ' h), chartVal_of_homog P u e hF⟩
  have hBD : ∀ {Q' : Ideal (MRing (extIdx ι J) R)}, Q'.IsPrime → IsMultiHomogIdeal Q' → IsRelevant Q' →
      blowUpOf P u ≤ Q' → Q'.comap (liftForm (ι := ι) (J := J) (R := R)) ≤ W → Q' ≤ Q →
      ∀ z ∈ B, z ∈ blowUpLocRing P u Q' := by
    intro Q' h1 h2 h3 h4 h5 h6 z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨v, rfl⟩ := hz
      have h := hτD h6 (isWeightedHomogeneous_X R (blockWeight (extIdx ι J)) v)
      rwa [chartVal, eval₂_X] at h
    | algebraMap r =>
      have h := homLocRing_le_blowUpOverLoc P W u r.2
      simp only [blowUpOverLoc, Subring.mem_iInf] at h
      exact h Q' ⟨h1, h2, h3, h4, h5⟩
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2
  have hBQ := hBD hQp hQh (fun o => ⟨e o, he o⟩) hQle hQW.le le_rfl
  have hBQ₀ := hBD hQ₀p hQ₀h hQ₀r hQ₀le hQ₀W.le hle

  obtain ⟨hloc, hunit⟩ := blowUpLocRing_isLocal P u Q hQp hQle
  obtain ⟨hloc₀, hunit₀⟩ := blowUpLocRing_isLocal P u Q₀ hQ₀p hQ₀le
  let f : B →+* blowUpLocRing P u Q :=
    ((B.val : B →ₐ[homLocRing P W] FractionRing (MRing ι R ⧸ P)) : B →+* _).codRestrict _ fun z => hBQ z z.2
  let f₀ : B →+* blowUpLocRing P u Q₀ :=
    ((B.val : B →ₐ[homLocRing P W] FractionRing (MRing ι R ⧸ P)) : B →+* _).codRestrict _ fun z => hBQ₀ z z.2
  let 𝔮 : Ideal B := (IsLocalRing.maximalIdeal _).comap f
  let 𝔮₀ : Ideal B := (IsLocalRing.maximalIdeal _).comap f₀
  have hmem : ∀ z, z ∈ 𝔮 ↔ ¬ IsUnit (f z) := fun z => by
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hmem₀ : ∀ z, z ∈ 𝔮₀ ↔ ¬ IsUnit (f₀ z) := fun z => by
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hform : ∀ {F : MRing (extIdx ι J) R} {b : Option K → ℕ} (hF : IsMultiHomog F b),
      ((⟨_, hτB F⟩ : B) ∈ 𝔮 ↔ F ∈ Q) := fun {F} {b} hF => by
    rw [hmem, hunit _ b F _ hF (hG b) (hGQ b) (chartVal_of_homog P u e hF), not_not]
  have hform₀ : ∀ {F : MRing (extIdx ι J) R} {b : Option K → ℕ} (hF : IsMultiHomog F b),
      ((⟨_, hτB F⟩ : B) ∈ 𝔮₀ ↔ F ∈ Q₀) := fun {F} {b} hF => by
    rw [hmem₀, hunit₀ _ b F _ hF (hG b) (fun h => hGQ b (hle h)) (chartVal_of_homog P u e hF), not_not]
  have hDD : blowUpLocRing P u Q ≤ blowUpLocRing P u Q₀ :=
    Subring.closure_mono fun z ⟨b, F, G', hF, hG', hG'Q, hz⟩ => ⟨b, F, G', hF, hG', fun h => hG'Q (hle h), hz⟩
  have hmono : 𝔮₀ ≤ 𝔮 := by
    intro z hz
    rw [hmem₀] at hz
    rw [hmem]
    intro hu
    exact hz (hu.map (Subring.inclusion hDD))

  have hx₀ : (⟨_, hτB (liftForm x)⟩ : B) ∈ 𝔮₀ := (hform₀ (isMultiHomog_liftForm hx)).mpr (by
    rw [← Ideal.mem_comap, hQ₀W]
    exact hxW)
  have h0 : (⊥ : Ideal B) < 𝔮₀ := by
    refine bot_lt_iff_ne_bot.mpr fun hb => ?_
    rw [hb, Ideal.mem_bot] at hx₀
    have h := congrArg Subtype.val hx₀
    rw [show ((⟨_, hτB (liftForm x)⟩ : B) : FractionRing (MRing ι R ⧸ P)) = chartVal P u e (liftForm x) from rfl,
      chartVal_of_homog P u e (isMultiHomog_liftForm hx), blowUpFrac_apply, blowUpEval_liftForm] at h
    exact div_ne_zero (hL x hxP) (hφne (hG _) fun h' => hGQ _ (hQle h')) h

  obtain ⟨F, hFQ, hFQ₀⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hne)
  obtain ⟨b, hbQ₀⟩ : ∃ b, weightedHomogeneousComponent (blockWeight (extIdx ι J)) b F ∉ Q₀ := by
    by_contra h
    push_neg at h
    apply hFQ₀
    rw [← sum_weightedHomogeneousComponent (blockWeight (extIdx ι J)) F]
    exact finsum_induction (· ∈ Q₀) (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) h
  have hFb := weightedHomogeneousComponent_isWeightedHomogeneous (R := R) (w := blockWeight (extIdx ι J)) b F
  have h01 : 𝔮₀ < 𝔮 := by
    refine lt_of_le_of_ne hmono fun h => hbQ₀ ((hform₀ hFb).mp ?_)
    rw [h]
    exact (hform hFb).mpr (hQh F hFQ b)

  have e1 := Ideal.height_add_one_le_of_lt_of_isPrime h0
  have e2 := Ideal.height_add_one_le_of_lt_of_isPrime h01
  rw [Ideal.height_bot] at e1
  have h2 : (2 : ℕ∞) ≤ 𝔮.height :=
    calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
      _ ≤ 𝔮₀.height + 1 := add_le_add e1 le_rfl
      _ ≤ 𝔮.height := e2
  haveI : Algebra.FiniteType (homLocRing P W) B :=
    Algebra.FiniteType.adjoin_of_finite (R := homLocRing P W) (t := Set.range (chartCoord P u e)) (Set.finite_range _)
  haveI hAlg : Algebra.IsAlgebraic (homLocRing P W) B := by
    refine (Subalgebra.isAlgebraic_iff B).mp (Algebra.isAlgebraic_adjoin_iff.mpr ?_)
    rintro _ ⟨⟨o, i⟩, rfl⟩
    cases o with
    | none =>
      obtain ⟨i₀, hi₀⟩ := powMonomial_not_mem hWp hWrel N
      have hmP : powMonomial N i₀ ∉ P := fun h => hi₀ (hPW h)
      have ha : ∀ k : J, algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (Ideal.Quotient.mk P (u k)) /
          algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (Ideal.Quotient.mk P (powMonomial N i₀)) ∈
            homLocRing P W := fun k =>
        Subring.subset_closure ⟨N, u k, powMonomial N i₀, hu k, isMultiHomog_powMonomial N i₀, hi₀, rfl⟩
      have hj : algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (Ideal.Quotient.mk P (u (e none))) ≠ 0 :=
        fun h => hφe none (by rw [← h]; exact blowUpFrac_X_none P u (e none))
      have key : chartCoord P u e ⟨none, i⟩ =
          (algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (Ideal.Quotient.mk P (u i)) /
            algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (Ideal.Quotient.mk P (powMonomial N i₀))) /
          (algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (Ideal.Quotient.mk P (u (e none))) /
            algebraMap (MRing ι R ⧸ P) (FractionRing (MRing ι R ⧸ P)) (Ideal.Quotient.mk P (powMonomial N i₀))) := by
        show blowUpFrac P u (X ⟨none, i⟩) * (blowUpFrac P u (X ⟨none, e none⟩))⁻¹ = _ / _
        rw [show blowUpFrac P u (X ⟨none, i⟩) = _ from blowUpFrac_X_none P u i,
          show blowUpFrac P u (X ⟨none, e none⟩) = _ from blowUpFrac_X_none P u (e none),
          div_div_div_cancel_right₀ (hL _ hmP), div_eq_mul_inv]
      rw [key]
      exact isAlgebraic_div (⟨_, ha i⟩ : homLocRing P W) ⟨_, ha (e none)⟩ (div_ne_zero hj (hL _ hmP))
    | some k =>
      have hnot : (X ⟨k, e (some k)⟩ : MRing ι R) ∉ W := fun h => he (some k) (by
        rw [← hQW, Ideal.mem_comap, liftForm_X] at h
        exact h)
      have hmemA : chartCoord P u e ⟨some k, i⟩ ∈ homLocRing P W := by
        refine Subring.subset_closure ⟨Pi.single k 1, X ⟨k, i⟩, X ⟨k, e (some k)⟩,
          isWeightedHomogeneous_X R (blockWeight ι) ⟨k, i⟩,
          isWeightedHomogeneous_X R (blockWeight ι) ⟨k, e (some k)⟩, hnot, ?_⟩
        show blowUpFrac P u (X ⟨some k, i⟩) * (blowUpFrac P u (X ⟨some k, e (some k)⟩))⁻¹ = _
        rw [show blowUpFrac P u (X ⟨some k, i⟩) = _ from blowUpFrac_X_some P u k i,
          show blowUpFrac P u (X ⟨some k, e (some k)⟩) = _ from blowUpFrac_X_some P u k (e (some k)),
          div_eq_mul_inv]
      exact isAlgebraic_algebraMap (⟨_, hmemA⟩ : homLocRing P W)
  have hinj : Function.Injective (algebraMap (homLocRing P W) B) := fun a a' h => by
    have h' := congrArg (fun z : B => (z : FractionRing (MRing ι R ⧸ P))) h
    exact Subtype.ext h'
  have hdi := DimensionInequality.full (homLocRing P W) B hinj 𝔮
  rw [trdeg_eq_zero (R := homLocRing P W) (A := B), add_zero] at hdi
  have h3 : 𝔮.height ≤ (𝔮.under (homLocRing P W)).height :=
    Cardinal.ofENat_le_ofENat.mp (le_trans le_self_add hdi)
  have h4 : (𝔮.under (homLocRing P W)).height ≤ 1 := by
    have h := Ideal.height_le_ringKrullDim_of_isPrime (I := 𝔮.under (homLocRing P W))
    rw [hD] at h
    exact_mod_cast h
  have h5 := h2.trans (h3.trans h4)
  norm_num at h5
end GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocFibreFinite
