-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_exists_blowUp_centre_b6fb434fed68
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:52:51.01581+00:00
-- url     : https://prove2.me/submissions/8bbfb1eb-96b2-4783-a543-ff4f74ab8604

import Mathlib
import Definitions.hex_a1.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreSemilocalCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_c2.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpValuationCentre
import Theorems.hex_19.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockScale_e52a7fad7c7e
import Theorems.hex_ca.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_of_isMultiHomog_66b7247bda83
import Theorems.hex_a2.hex_87.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_eval__blockVar_eq_zero_iff_c740fb32ad59
import Theorems.hex_0e.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ContractRelevant_rename_weightedHomogeneousComponent_550dd4a17607
import Theorems.hex_d7.hex_64.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomogIdeal_blowUpOf_82c52e9c4e5f
import Theorems.hex_ca.hex_24.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_liftForm_0010deaac07c
import Theorems.hex_d6.hex_80.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_powMonomial_71414389f897
import Theorems.hex_37.hex_60.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_liftForm_C_d98d1f1a22f5
import Theorems.hex_16.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_liftForm_X_709b97b21fde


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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} {J : Type} [Fintype J] {O : Type u} [CommRing O]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (P W : Ideal (MRing ι O)) [P.IsPrime] (hPh : IsMultiHomogIdeal P)
    (hW : W.IsPrime) (hPW : P ≤ W) (hWrel : IsRelevant W) (N : K → ℕ) (u : J → MRing ι O)
    (hu : ∀ j, IsMultiHomog (u j) N) (hu' : ∃ j, u j ∉ P)
    (V : ValuationSubring (FractionRing (MRing ι O ⧸ P))) (hAV : homLocRing P W ≤ V.toSubring) :
    ∃ W' : Ideal (MRing (extIdx ι J) O),
      W'.IsPrime ∧ IsMultiHomogIdeal W' ∧ IsRelevant W' ∧ blowUpOf P u ≤ W' ∧
        W'.comap (liftForm (ι := ι) (J := J) (R := O)) ≤ W ∧ blowUpLocRing P u W' ≤ V.toSubring := by
  classical
  set L := FractionRing (MRing ι O ⧸ P)
  let τ : MRing (extIdx ι J) O →+* L := (algebraMap (MRing ι O ⧸ P) L).comp (blowUpEval P u)
  let q : MRing ι O →+* L := (algebraMap (MRing ι O ⧸ P) L).comp (Ideal.Quotient.mk P)
  have hτl : ∀ f, τ (liftForm f) = q f := fun f => by
    simp only [τ, q, RingHom.comp_apply, blowUpEval_liftForm]
  have hτX : ∀ (k : K) (i : ι k), τ (X ⟨some k, i⟩) = q (X ⟨k, i⟩) := fun k i => by
    rw [← hτl, liftForm_X]
  have hτY : ∀ l : J, τ (X ⟨none, l⟩) = q (u l) := fun l => by
    simp [τ, q, blowUpEval, blowUpSubst]
  have hq0 : ∀ f, q f = 0 ↔ f ∈ P := fun f => by
    simp only [q, RingHom.comp_apply]
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ L), Ideal.Quotient.eq_zero_iff_mem]
  have hAgen : ∀ (b : K → ℕ) (f g : MRing ι O), IsMultiHomog f b → IsMultiHomog g b → g ∉ W →
      q f / q g ∈ V := fun b f g hf hg hgW => hAV (Subring.subset_closure ⟨b, f, g, hf, hg, hgW, rfl⟩)
  choose ik hik using hWrel
  obtain ⟨j, hjP, hjmax⟩ : ∃ j, u j ∉ P ∧ ∀ l, u l ∉ P → V.valuation (q (u l)) ≤ V.valuation (q (u j)) := by
    obtain ⟨j₀, hj₀⟩ := hu'
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => u j ∉ P)
      (fun j => V.valuation (q (u j))) ⟨j₀, by simpa using hj₀⟩
    exact ⟨j, (Finset.mem_filter.mp hj).2, fun l hl => hmax l (by simpa using hl)⟩
  let e : (o : Option K) → extIdx ι J o := fun o =>
    match o with
    | none => j
    | some k => ik k
  let t : Option K → L := fun o => τ (X ⟨o, e o⟩)
  have ht : ∀ o, t o ≠ 0 := by
    rintro (_ | k)
    · show τ (X ⟨none, j⟩) ≠ 0
      rw [hτY, Ne, hq0]
      exact hjP
    · show τ (X ⟨some k, ik k⟩) ≠ 0
      rw [hτX, Ne, hq0]
      exact fun h => hik k (hPW h)
  let a : (Σ o, extIdx ι J o) → L := fun s => τ (X s) / t s.1
  have ha : ∀ s, a s ∈ V := by
    rintro ⟨_ | k, i⟩
    · show τ (X ⟨none, i⟩) / τ (X ⟨none, j⟩) ∈ V
      rw [show τ (X ⟨none, i⟩) = q (u i) from hτY i, hτY]
      by_cases hi : u i ∈ P
      · rw [(hq0 _).2 hi, zero_div]
        exact V.zero_mem
      · refine V.mem_of_valuation_le_one _ ?_
        rw [map_div₀]
        have hj0 : V.valuation (q (u j)) ≠ 0 := by
          rw [Ne, Valuation.zero_iff, hq0]
          exact hjP
        exact (div_le_one₀ (zero_lt_iff.2 hj0)).2 (hjmax i hi)
    · show τ (X ⟨some k, i⟩) / τ (X ⟨some k, ik k⟩) ∈ V
      rw [show τ (X ⟨some k, i⟩) = q (X ⟨k, i⟩) from hτX k i, hτX]
      exact hAgen (Pi.single k 1) _ _ (isWeightedHomogeneous_X _ _ _) (isWeightedHomogeneous_X _ _ _) (hik k)
  have hC : ∀ r, (τ.comp C) r ∈ V := fun r => by
    have h := hAgen 0 (C r) 1 (isWeightedHomogeneous_C _ _) (isWeightedHomogeneous_one _ _)
      (fun h => hW.ne_top ((Ideal.eq_top_iff_one _).2 h))
    rw [map_one, div_one] at h
    rwa [RingHom.comp_apply, ← liftForm_C, hτl]
  let cV : O →+* V := (τ.comp C).codRestrict V hC
  let aV : (Σ o, extIdx ι J o) → V := fun s => ⟨a s, ha s⟩
  let ψV : MRing (extIdx ι J) O →+* V := eval₂Hom cV aV
  have hψ : ∀ F, (ψV F : L) = eval₂ (τ.comp C) a F := fun F => by
    have h := eval₂_comp_left V.subtype cV aV F
    exact h
  have hτψ : ∀ F b, IsMultiHomog F b → τ F = (∏ o, t o ^ b o) * ψV F := by
    intro F b hF
    rw [hψ, ← eval₂_blockScale _ t a hF]
    have h1 : (fun s : (Σ o, extIdx ι J o) => t s.1 * a s) = τ ∘ X :=
      funext fun s => mul_div_cancel₀ _ (ht s.1)
    rw [h1]
    conv_lhs => rw [← eval₂_eta F]
    exact eval₂_comp_left τ C X F
  have hM : ∀ b : Option K → ℕ, (∏ o, t o ^ b o) ≠ 0 := fun b =>
    Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (ht o)
  let ρ : V →+* IsLocalRing.ResidueField V := IsLocalRing.residue V
  let Φ : MRing (extIdx ι J) O →+* MvPolynomial (Option K) (IsLocalRing.ResidueField V) :=
    eval₂Hom ((C : IsLocalRing.ResidueField V →+* _).comp (ρ.comp cV)) (fun s => X s.1 * C (ρ (aV s)))
  have hΦhom : ∀ F b, IsMultiHomog F b → Φ F = monomial (Finsupp.equivFunOnFinite.symm b) (ρ (ψV F)) := by
    intro F b hF
    have h := eval₂_blockVar_of_isMultiHomog (ρ.comp cV) (fun s => ρ (aV s)) hF
    have h2 : eval₂ (ρ.comp cV) (fun s => ρ (aV s)) F = ρ (ψV F) := (eval₂_comp_left ρ cV aV F).symm
    rw [h2] at h
    exact h
  have hmem : ∀ F b, IsMultiHomog F b → (F ∈ RingHom.ker Φ ↔ ψV F ∈ IsLocalRing.maximalIdeal V) := by
    intro F b hF
    rw [RingHom.mem_ker, hΦhom F b hF, monomial_eq_zero, IsLocalRing.residue_eq_zero_iff]
  have hker : ∀ F, F ∈ RingHom.ker Φ ↔
      ∀ b, weightedHomogeneousComponent (blockWeight (extIdx ι J)) b F ∈ RingHom.ker Φ := fun F => by
    simp only [RingHom.mem_ker]
    exact eval₂_blockVar_eq_zero_iff (ρ.comp cV) (fun s => ρ (aV s)) F
  refine ⟨RingHom.ker Φ, RingHom.ker_isPrime Φ, fun F hF b => (hker F).1 hF b, ?_, ?_, ?_, ?_⟩
  ·
    intro o
    refine ⟨e o, ?_⟩
    have h1 : aV ⟨o, e o⟩ = 1 := Subtype.ext (div_self (ht o))
    rw [RingHom.mem_ker]
    simp only [Φ, eval₂Hom_X', h1, map_one, mul_one]
    exact X_ne_zero _
  ·
    intro F hF
    rw [hker]
    intro b
    have hFb := isMultiHomogIdeal_blowUpOf hPh N u hu F hF b
    have hh := weightedHomogeneousComponent_isWeightedHomogeneous (w := blockWeight (extIdx ι J)) b F
    rw [hmem _ b hh]
    have h0 : τ (weightedHomogeneousComponent (blockWeight (extIdx ι J)) b F) = 0 := by
      show algebraMap _ L (Polynomial.eval 1 (aeval (blowUpSubst P u) _)) = 0
      rw [(RingHom.mem_ker).mp hFb, Polynomial.eval_zero, map_zero]
    rw [hτψ _ b hh, mul_eq_zero] at h0
    have h0' : ψV (weightedHomogeneousComponent (blockWeight (extIdx ι J)) b F) = 0 :=
      Subtype.ext (h0.resolve_left (hM b))
    rw [h0']
    exact Ideal.zero_mem _
  ·
    intro f hf
    rw [Ideal.mem_comap, hker] at hf
    suffices hc : ∀ c, weightedHomogeneousComponent (blockWeight ι) c f ∈ W by
      rw [← sum_weightedHomogeneousComponent (blockWeight ι) f,
        finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f)]
      exact Ideal.sum_mem _ fun c _ => hc c
    intro c
    by_contra hcW
    set fc := weightedHomogeneousComponent (blockWeight ι) c f
    have hfc : IsMultiHomog fc c := weightedHomogeneousComponent_isWeightedHomogeneous _ _
    have hlift : weightedHomogeneousComponent (blockWeight (extIdx ι J)) (liftMDeg c) (liftForm f) =
        liftForm fc := by
      have h := FieldNumbers.ContractRelevant.rename_weightedHomogeneousComponent
        (ι := ι) (ι' := extIdx ι J) (j := some) (g := fun v => (⟨some v.1, v.2⟩ : Σ o, extIdx ι J o))
        (fun _ => rfl) (Option.some_injective K)
        (fun v w h => Sigma.ext (Option.some_injective _ (congrArg Sigma.fst h))
          (Sigma.mk.inj_iff.mp h).2) (R := O) c f
      have hext : Function.extend some c 0 = liftMDeg c := by
        funext o
        cases o with
        | none =>
          rw [Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => Option.some_ne_none k hk)]
          rfl
        | some k => rw [(Option.some_injective K).extend_apply]; rfl
      rw [hext] at h
      exact h.symm
    have h1 := hf (liftMDeg c)
    rw [hlift, hmem _ _ (isMultiHomog_liftForm hfc)] at h1
    have hM' : (∏ o, t o ^ liftMDeg c o) = q (powMonomial c ik) := by
      rw [Fintype.prod_option]
      simp only [liftMDeg, Option.elim, pow_zero, one_mul, powMonomial, map_prod, map_pow]
      refine Finset.prod_congr rfl fun k _ => ?_
      show τ (X ⟨some k, ik k⟩) ^ c k = _
      rw [hτX]
    have hpm : powMonomial c ik ∉ W := fun h =>
      (W.primeCompl.prod_mem fun k _ => W.primeCompl.pow_mem (hik k) _ : powMonomial c ik ∈ W.primeCompl) h
    have hinv := hAgen c _ _ (isMultiHomog_powMonomial c ik) hfc hcW
    have hqf : q fc ≠ 0 := fun h => hcW (hPW ((hq0 _).1 h))
    have hqm : q (powMonomial c ik) ≠ 0 := fun h => hpm (hPW ((hq0 _).1 h))
    have heq := hτψ _ _ (isMultiHomog_liftForm hfc)
    rw [hτl, hM'] at heq
    have hψ0 : (ψV (liftForm fc) : L) ≠ 0 := fun h => hqf (by rw [heq, h, mul_zero])
    have key : (ψV (liftForm fc) : L) * (q (powMonomial c ik) / q fc) = 1 := by
      rw [heq]
      field_simp
    have hunit : IsUnit (ψV (liftForm fc)) := IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext key)
    exact (IsLocalRing.mem_maximalIdeal _).1 h1 hunit
  ·
    refine Subring.closure_le.2 ?_
    rintro z ⟨b, F, G, hF, hG, hGW', rfl⟩
    show τ F / τ G ∈ V
    rw [hτψ F b hF, hτψ G b hG, mul_div_mul_left _ _ (hM b)]
    have hG' : IsUnit (ψV G) := by
      by_contra hnu
      exact hGW' ((hmem G b hG).2 ((IsLocalRing.mem_maximalIdeal _).2 hnu))
    refine V.mem_of_valuation_le_one _ ?_
    rw [map_div₀, (V.valuation_eq_one_iff _).1 hG', div_one]
    exact V.valuation_le_one _
end GroundTheory.Heights₂.Heights.NumbersDVR
