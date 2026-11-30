-- Prove2me | solution 1 for UpperTheory.valuation_kummerElement_at_conjugate_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:38:35.489776+00:00
-- url     : https://prove2.me/submissions/497db86b-25d2-4749-ae8d-41cffa626c55

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_4a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_ImportsBis
import Definitions.hex_4b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_SplitInj
import Definitions.hex_19.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_SplitProd
import Definitions.hex_99.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_ValuationKummerElementAtConjugatePrime
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_4e.hex_8b.Thm_UpperTheory_V_Stick_red
import Theorems.hex_d7.hex_1d.Thm_UpperTheory_V_Stick_splitInj
import Theorems.hex_0f.hex_29.Thm_UpperTheory_V_Stick_splitProd
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise
private theorem val_int {E : Type} [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) {r : 𝓞 E} (hr : r ≠ 0) :
    v.valuation E (algebraMap (𝓞 E) E r) = WithZero.exp (-FractionalIdeal.count E v
      (FractionalIdeal.spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E r))) := by
  classical
  have hr' : algebraMap (𝓞 E) E r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hr
  have hI : FractionalIdeal.spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E r) ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact hr'
  have h : FractionalIdeal.spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E r) =
      FractionalIdeal.spanSingleton (𝓞 E)⁰ ((algebraMap (𝓞 E) E 1)⁻¹) * ↑(Ideal.span {r}) := by
    rw [map_one, inv_one, FractionalIdeal.spanSingleton_one, one_mul,
      FractionalIdeal.coeIdeal_span_singleton]
  rw [FractionalIdeal.count_well_defined E v hI h, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_if_neg hr, Ideal.span_singleton_one, ← Ideal.one_eq_top, Associates.mk_one,
    Associates.factors_one, Associates.count_zero v.associates_irreducible]
  simp
private theorem val_count {E : Type} [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) {α : E} (hα : α ≠ 0) :
    v.valuation E α = WithZero.exp (-FractionalIdeal.count E v
      (FractionalIdeal.spanSingleton (𝓞 E)⁰ α)) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 E) α
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hα
  have hb' : algebraMap (𝓞 E) E b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hb0
  have ha' : algebraMap (𝓞 E) E a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr ha0
  have hIa : FractionalIdeal.spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E a) ≠ 0 := by
    rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact ha'
  have hIb : (FractionalIdeal.spanSingleton (𝓞 E)⁰ (algebraMap (𝓞 E) E b))⁻¹ ≠ 0 := by
    rw [Ne, inv_eq_zero, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact hb'
  rw [div_eq_mul_inv, ← FractionalIdeal.spanSingleton_mul_spanSingleton, ← FractionalIdeal.spanSingleton_inv,
    FractionalIdeal.count_mul E v hIa hIb, FractionalIdeal.count_inv, map_mul, map_inv₀,
    val_int v ha0, val_int v hb0, neg_add, neg_neg, WithZero.exp_add]
  simp [WithZero.exp_neg]
private theorem count_fam {E ι : Type} [Field E] [NumberField E] [Fintype ι]
    (P : ι → HeightOneSpectrum (𝓞 E)) (hP : Function.Injective P) (k : ι → ℤ) (t : ι) :
    FractionalIdeal.count E (P t) (∏ s, (((P s).asIdeal : FractionalIdeal (𝓞 E)⁰ E)) ^ k s) = k t := by
  classical
  rw [FractionalIdeal.count_prod E (P t) _ _ fun s _ =>
    zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.2 (P s).ne_bot)]
  rw [Finset.sum_eq_single t]
  · exact FractionalIdeal.count_zpow_self E (P t) _
  · intro s _ hs
    rw [FractionalIdeal.count_zpow, FractionalIdeal.count_maximal_coprime E (P t) fun h => hs (hP h), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ t) h
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise
namespace UpperTheory
theorem _root_.solution :
    ∀ (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K] (b r : ℕ) (v w : HeightOneSpectrum (𝓞 K)) (X : K) (t : (ZMod M)ˣ), r.Prime → r ≡ 1 [MOD M] → IsX M K b v.asIdeal X → (r : 𝓞 K) ∈ v.asIdeal → w.asIdeal = conjI M K v.asIdeal t → w.valuation K X = w.valuation K (r : K) ^ th M b t := by
  intro M _ K _ _ _ b r v w X t hr hr1 hX hrv hw
  haveI : Fact r.Prime := ⟨hr⟩
  have hndvd : ¬ r ∣ M := by
    intro hd
    have h1 : M ∣ r - 1 := (Nat.modEq_iff_dvd' hr.one_le).mp hr1.symm
    have h2 : r ∣ r - 1 := Nat.dvd_trans hd h1
    have h3 : 0 < r - 1 := by have := hr.two_le; omega
    have := Nat.le_of_dvd h3 h2
    have := hr.two_le
    omega
  have hcop : r.Coprime M := (Nat.Prime.coprime_iff_not_dvd hr).mpr hndvd
  haveI hlies : v.asIdeal.LiesOver (Ideal.span {(r : ℤ)}) := by
    constructor
    have hmax : (Ideal.span {(r : ℤ)}).IsMaximal :=
      ((Ideal.span_singleton_prime (by exact_mod_cast hr.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hr)).isMaximal (by simp [hr.ne_zero])
    refine hmax.eq_of_le (Ideal.IsPrime.comap _).ne_top ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    show algebraMap ℤ (𝓞 K) (r : ℤ) ∈ v.asIdeal
    simpa using hrv
  have hdeg : v.asIdeal.inertiaDeg ℤ = 1 := by
    rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd r K v.asIdeal hndvd]
    have : (r : ZMod M) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff r 1 M).mpr hr1
      simpa using this
    rw [this, orderOf_one]
  have hnorm : Ideal.absNorm v.asIdeal = r := by
    rw [← Ideal.absNorm_pow_inertiaDeg (Ideal.span {(r : ℤ)}) v.asIdeal, hdeg, pow_one]
    simp [Ideal.absNorm_span_singleton]
  obtain ⟨π, hπ⟩ := (red K r v.asIdeal).1 hnorm
  obtain ⟨hprime, hprod⟩ := splitProd M K r π hcop
  have hinj := splitInj M K r π hcop
  rw [hπ] at hprime hprod hinj
  let fam : (ZMod M)ˣ → HeightOneSpectrum (𝓞 K) := fun s =>
    ⟨conjI M K v.asIdeal s, Ideal.isPrime_of_prime (hprime s), (hprime s).ne_zero⟩
  have hfam : Function.Injective fam := by
    intro s s' h
    exact hinj (congrArg HeightOneSpectrum.asIdeal h)
  obtain rfl : w = fam t := HeightOneSpectrum.ext hw
  have hX0 : X ≠ 0 := left_ne_zero_of_mul_eq_one hX.1
  have hr0 : (r : 𝓞 K) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hrK : (r : K) = algebraMap (𝓞 K) K (r : 𝓞 K) := by simp
  rw [val_count (fam t) hX0, hX.2, hrK, val_int (fam t) hr0,
    ← FractionalIdeal.coeIdeal_span_singleton, ← hprod]
  have hcoe : ((∏ s, conjI M K v.asIdeal s : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) =
      ∏ s, (((fam s).asIdeal : FractionalIdeal (𝓞 K)⁰ K)) ^ ((fun _ => (1 : ℤ)) s) := by
    simp only [zpow_one]
    exact map_prod (FractionalIdeal.coeIdealHom (𝓞 K)⁰ K) _ _
  have hX2 : (∏ s, ((conjI M K v.asIdeal s : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) ^ th M b (s : ZMod M)) =
      ∏ s, (((fam s).asIdeal : FractionalIdeal (𝓞 K)⁰ K)) ^ ((fun s : (ZMod M)ˣ => th M b (s : ZMod M)) s) := rfl
  rw [hcoe, hX2, count_fam fam hfam, count_fam fam hfam, ← WithZero.exp_zsmul]
  simp
end UpperTheory
