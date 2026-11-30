-- Prove2me | solution 1 for GlobalTheory.EmbeddingPlace.exists_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:44:14.404809+00:00
-- url     : https://prove2.me/submissions/ec8f7763-b28f-45de-9cce-aacfb1710c4f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_aa.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceOfValuationRing
import Theorems.hex_35.hex_96.Thm_GlobalTheory_EmbeddingPlace_finitePlace_le_one_iff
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


section
open NumberField IsDedekindDomain Formalism.BasicNotions
namespace GlobalTheory.EmbeddingPlace
open NumberField IsDedekindDomain in
private theorem valuation_le_one_iff_exists_eq_mul_inv_of_notMem {R L : Type} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L] (v : HeightOneSpectrum R) (x : L) :
    v.valuation L x ≤ 1 ↔
      ∃ a, ∃ s ∉ v.asIdeal, x = algebraMap R L a * (algebraMap R L s)⁻¹ := by
  rw [← Valuation.mem_valuationSubring_iff,
    ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
    ← ValuationSubring.mem_toSubring, HeightOneSpectrum.valuationSubringAtPrime_toSubring,
    Subalgebra.mem_toSubring]
  simp only [Localization.subalgebra.ofField]
  change (∃ a s, ∃ (_ : s ∈ v.asIdeal.primeCompl),
      x = algebraMap R L a * (algebraMap R L s)⁻¹) ↔ _
  exact ⟨fun ⟨a, s, hs, h⟩ => ⟨a, s, hs, h⟩, fun ⟨a, s, hs, h⟩ => ⟨a, s, hs, h⟩⟩
open NumberField IsDedekindDomain in
private theorem exists_heightOneSpectrum_range_iff_finitePlace_le_one {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {K : Type} [Field K] [NumberField K] (p : ℕ) (hp : p ≠ 0)
    (hpO : (p : O) ∈ IsLocalRing.maximalIdeal O) (ι : K →+* FractionRing O) :
    ∃ la : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ la.asIdeal ∧
      ∀ x : K, ι x ∈ (algebraMap O (FractionRing O)).range ↔ FinitePlace.mk la x ≤ 1 := by
  have hinj := IsFractionRing.injective O (FractionRing O)
  have hint : ∀ y : 𝓞 K, IsIntegral O (ι (algebraMap (𝓞 K) K y)) := fun y =>
    IsIntegral.map_of_comp_eq (algebraMap ℤ O) ι (RingHom.ext_int _ _)
      (RingOfIntegers.isIntegral_coe y)
  let ψ : 𝓞 K →+* O :=
    { toFun := fun y => IsIntegralClosure.mk' O (ι (algebraMap (𝓞 K) K y)) (hint y)
      map_one' := hinj (by simp [IsIntegralClosure.algebraMap_mk'])
      map_mul' := fun a b => hinj (by simp [IsIntegralClosure.algebraMap_mk'])
      map_zero' := hinj (by simp [IsIntegralClosure.algebraMap_mk'])
      map_add' := fun a b => hinj (by simp [IsIntegralClosure.algebraMap_mk']) }
  have hψ : ∀ y : 𝓞 K, algebraMap O (FractionRing O) (ψ y) = ι (algebraMap (𝓞 K) K y) :=
    fun y => IsIntegralClosure.algebraMap_mk' O _ (hint y)
  let P : Ideal (𝓞 K) := (IsLocalRing.maximalIdeal O).comap ψ
  have hpP : (p : 𝓞 K) ∈ P := Ideal.mem_comap.mpr (by rw [map_natCast]; exact hpO)
  have hPne : P ≠ ⊥ := by
    intro h
    have hp0 := hpP
    rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hp0
    exact hp hp0
  have hunitP : ∀ s : 𝓞 K, s ∉ P → IsUnit (ψ s) := fun s hs =>
    IsLocalRing.notMem_maximalIdeal.mp hs
  let la : HeightOneSpectrum (𝓞 K) :=
    { asIdeal := P, isPrime := Ideal.IsPrime.comap ψ, ne_bot := hPne }
  refine ⟨la, hpP, fun x => ?_⟩
  rw [_root_.GlobalTheory.EmbeddingPlace.finitePlace_le_one_iff]
  constructor
  · rintro ⟨o, ho⟩
    by_contra hx
    push_neg at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hy : la.valuation K x⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hx
    obtain ⟨a, s, hs, hxa⟩ := (valuation_le_one_iff_exists_eq_mul_inv_of_notMem la x⁻¹).mp hy.le
    have hs0 : algebraMap (𝓞 K) K s ≠ 0 := by
      have : s ≠ 0 := by
        rintro rfl
        exact hs (zero_mem _)
      exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr this
    have hsa : algebraMap (𝓞 K) K a = x⁻¹ * algebraMap (𝓞 K) K s := by
      rw [hxa, inv_mul_cancel_right₀ hs0]
    have hvs : la.valuation K (algebraMap (𝓞 K) K s) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap]
      exact le_antisymm (la.intValuation_le_one s)
        (not_lt.mp fun h => hs ((la.intValuation_lt_one_iff_mem s).mp h))
    have hva : la.intValuation a < 1 := by
      rw [← HeightOneSpectrum.valuation_of_algebraMap (K := K)]
      change la.valuation K (algebraMap (𝓞 K) K a) < 1
      rw [hsa, map_mul, hvs, mul_one]
      exact hy
    have ha : ψ a ∈ IsLocalRing.maximalIdeal O :=
      Ideal.mem_comap.mp ((la.intValuation_lt_one_iff_mem a).mp hva)
    have heq : o * ψ a = ψ s := hinj (by
      rw [map_mul, ho, hψ, hψ, hsa, map_mul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hx0,
        map_one, one_mul])
    have hunit : IsUnit (o * ψ a) := by
      rw [heq]
      exact hunitP s hs
    exact (IsLocalRing.mem_maximalIdeal _).mp ha (isUnit_of_mul_isUnit_right hunit)
  · intro h
    obtain ⟨a, s, hs, rfl⟩ := (valuation_le_one_iff_exists_eq_mul_inv_of_notMem la x).mp h
    refine ⟨ψ a * ↑(hunitP s hs).unit⁻¹, ?_⟩
    rw [map_mul, map_units_inv, IsUnit.unit_spec, hψ, hψ, map_mul, map_inv₀]
end GlobalTheory.EmbeddingPlace
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions
open GlobalTheory GlobalTheory.EmbeddingPlace
open NumberField IsDedekindDomain
namespace GlobalTheory.EmbeddingPlace
namespace _root_.GlobalTheory.EmbeddingPlace
theorem _root_.solution : ∀ (D : _root_.Formalism.BasicNotions.D7) (Ks : Type) [Field Ks] [NumberField Ks] (i : D.ntw.Tw) (ι : Ks →+* FractionRing (D.ntw.O i)), ∃ la : HeightOneSpectrum (𝓞 Ks), ((D.ntw.l i : ℕ) : 𝓞 Ks) ∈ la.asIdeal ∧ ∀ x : Ks, ι x ∈ (algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i))).range ↔ FinitePlace.mk la x ≤ 1 := by
  intro D Ks _ _ i ι
  haveI := D.ntw.domO i
  haveI := D.ntw.dvrO i
  exact exists_heightOneSpectrum_range_iff_finitePlace_le_one (D.ntw.l i) (D.ntw.lPrime i).out.ne_zero (D.ntw.O_l i) ι
end _root_.GlobalTheory.EmbeddingPlace
end GlobalTheory.EmbeddingPlace
