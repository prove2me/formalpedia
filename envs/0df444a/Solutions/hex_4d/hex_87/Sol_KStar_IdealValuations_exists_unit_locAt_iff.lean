-- Prove2me | solution 1 for KStar.IdealValuations.exists_unit_locAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:34:20.487146+00:00
-- url     : https://prove2.me/submissions/f555b1e3-6713-449f-85a9-fbb492bc81c3

import Definitions.hex_24.hex_15.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_ResidueUnit
import Definitions.hex_cc.hex_1f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_Residue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
namespace KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K]
private theorem valuation_eq_exp_count_int (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) (ha : a ≠ 0) :
    v.valuation K (a : K) = WithZero.exp (-FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K))) := by
  have h1 : v.valuation K (a : K) = v.intValuation a := v.valuation_of_algebraMap a
  have h2 : FractionalIdeal.spanSingleton (𝓞 K)⁰ (a : K)
      = ((Ideal.span {a} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) :=
    (FractionalIdeal.coeIdeal_span_singleton a).symm
  rw [h1, h2, v.intValuation_if_neg ha, FractionalIdeal.count_coe K v (by simpa using ha)]
private theorem valuation_eq_exp_count (v : HeightOneSpectrum (𝓞 K)) (x : K) (hx : x ≠ 0) :
    v.valuation K x = WithZero.exp (-FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ x)) := by
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : (b : K) ≠ 0 := by exact_mod_cast hb0
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hx
    simp [← e]
  have e' : x * (b : K) = (a : K) := by
    rw [← e]; exact div_mul_cancel₀ _ hbK
  have h1 := valuation_eq_exp_count_int v a ha0
  have h2 := valuation_eq_exp_count_int v b hb0
  rw [← e', map_mul, h2, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul K v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx)
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hbK), neg_add, WithZero.exp_add] at h1
  exact mul_right_cancel₀ WithZero.exp_ne_zero h1
private theorem mem_locAt_iff (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    x ∈ locAt v.asIdeal ↔ v.valuation K x ≤ 1 := by
  have h : x ∈ locAt v.asIdeal ↔ x ∈ v.valuationSubringAtPrime K := Iff.rfl
  rw [h, HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
    Valuation.mem_valuationSubring_iff]
end KStar.IdealValuations
end

set_option autoImplicit false
open NumberField NumberField.IsCMField NumberField.Units IsDedekindDomain
open scoped nonZeroDivisors
open KStar KStar.IdealValuations
variable {K : Type*} [Field K] [NumberField K]
namespace KStar.IdealValuations
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (x : Kˣ) :
    (∃ u : (locAt v.asIdeal)ˣ, ((u : locAt v.asIdeal) : K) = (x : K)) ↔
      FractionalIdeal.count K v
        ((toPrincipalIdeal (𝓞 K) K x : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
          FractionalIdeal (𝓞 K)⁰ K) = 0 := by
  have key : v.valuation K (x : K) = 1 ↔ FractionalIdeal.count K v
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K)) = 0 := by
    rw [valuation_eq_exp_count v _ x.ne_zero, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]
  rw [coe_toPrincipalIdeal, ← key]
  constructor
  · rintro ⟨u, hu⟩
    have h1 := (mem_locAt_iff v _).mp (u : locAt v.asIdeal).2
    have h2 := (mem_locAt_iff v _).mp ((u⁻¹ : (locAt v.asIdeal)ˣ) : locAt v.asIdeal).2
    have h3 : ((u : locAt v.asIdeal) : K) * (((u⁻¹ : (locAt v.asIdeal)ˣ) : locAt v.asIdeal) : K)
        = 1 := congrArg Subtype.val u.mul_inv
    have h4 := congrArg (v.valuation K) h3
    rw [map_mul, map_one] at h4
    rw [← hu]
    exact eq_one_of_one_le_mul_left h1 h2 h4.ge
  · intro h
    have h1 : (x : K) ∈ locAt v.asIdeal := (mem_locAt_iff v _).mpr h.le
    have h2 : (x : K)⁻¹ ∈ locAt v.asIdeal := (mem_locAt_iff v _).mpr (by rw [map_inv₀, h]; simp)
    exact ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext (mul_inv_cancel₀ x.ne_zero),
      Subtype.ext (inv_mul_cancel₀ x.ne_zero)⟩, rfl⟩
end KStar.IdealValuations
