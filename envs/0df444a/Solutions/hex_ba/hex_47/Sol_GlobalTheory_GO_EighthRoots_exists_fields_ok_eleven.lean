-- Prove2me | solution 1 for GlobalTheory.GO.EighthRoots.exists_fields_ok_eleven
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:45:40.386256+00:00
-- url     : https://prove2.me/submissions/4e6da877-c7c1-4b28-b272-d53bed2bd6c5

import Mathlib
import Definitions.hex_1e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfCore
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
import Theorems.hex_ba.hex_8f.Thm_GlobalTheory_GO_EighthRoots_mem_Kq
import Theorems.hex_d7.hex_e8.Thm_GlobalTheory_GO_EighthRoots_quarticFields_ok
import Theorems.hex_eb.hex_5f.Thm_GlobalTheory_GO_EighthRoots_isPrime_eleven
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_GO_EighthRoots_ne_conjP_eleven
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_c4.hex_ae.Thm_Formalism_HF_P_natAbs_discr
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.EighthRoots
namespace GlobalTheory.GO.EighthRoots
theorem _root_.solution :
    ∃ X : Fields, X.Ok ∧ X.f = 2 ∧ IsGalois ℚ X.E ∧ (∀ s t : X.E ≃ₐ[ℚ] X.E, s * t = t * s) ∧
      Algebra.IsUnramifiedIn (𝓞 X.E) (Ideal.span {((11 : ℕ) : ℤ)}) ∧ (Ideal.span {((11 : ℕ) : 𝓞 X.Kq)}).IsPrime ∧
      ∀ Q : HeightOneSpectrum (𝓞 X.E), ((11 : ℕ) : 𝓞 X.E) ∈ Q.asIdeal → Q ≠ conjPrime₂ Q := by
  let E := CyclotomicField 8 ℚ
  haveI hE : IsCyclotomicExtension {8} ℚ E := CyclotomicField.isCyclotomicExtension 8 ℚ
  haveI : IsCMField E := IsCyclotomicExtension.Rat.isCMField E (S := {8}) ⟨8, rfl, by norm_num⟩
  haveI : IsGalois ℚ E := IsCyclotomicExtension.isGalois {8} ℚ E
  have hab : ∀ s t : E ≃ₐ[ℚ] E, s * t = t * s := (IsCyclotomicExtension.isMulCommutative {8} ℚ E).is_comm.comm
  have hirr := Polynomial.cyclotomic.irreducible_rat (n := 8) (by norm_num)
  have h4 : Module.finrank ℚ E = 4 := by
    rw [IsCyclotomicExtension.finrank (n := 8) E hirr]
    decide
  set ζ := IsCyclotomicExtension.zeta 8 ℚ E with hζdef
  have hζ : IsPrimitiveRoot ζ 8 := IsCyclotomicExtension.zeta_spec 8 ℚ E
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have hz4 : ζ ^ 4 = -1 := (hζ.pow (by norm_num) (show 8 = 4 * 2 by norm_num)).eq_neg_one_of_two_right
  let σ : E ≃ₐ[ℚ] E := IsCyclotomicExtension.fromZetaAut (hζ.pow_of_coprime 5 (by norm_num)) hirr
  have hσ : σ ζ = -ζ := by
    rw [IsCyclotomicExtension.fromZetaAut_spec]
    linear_combination ζ * hz4
  have hcζ : conj E ζ = -ζ ^ 3 := by
    let φ : E →+* ℂ := Classical.arbitrary _
    have hn : ‖φ ζ‖ = 1 := (hζ.map_of_injective φ.injective).norm'_eq_one (by norm_num)
    have h1 : conj E ζ = ζ⁻¹ := φ.injective (by
      rw [map_inv₀, Complex.inv_eq_conj hn]
      exact IsCMField.complexEmbedding_complexConj E φ ζ)
    rw [h1]
    exact inv_eq_of_mul_eq_one_right (by linear_combination -hz4)
  have h1 : σ ≠ 1 := fun h => hζ0 (by
    rw [h, AlgEquiv.one_apply] at hσ
    linear_combination hσ / 2)
  have h2 : σ * σ = 1 := IsCyclotomicExtension.algEquiv_eq_of_apply_eq {8} ℚ E fun n hn _ => by
    obtain rfl : n = 8 := hn
    exact ⟨ζ, hζ, by rw [AlgEquiv.mul_apply, hσ, map_neg, hσ, neg_neg, AlgEquiv.one_apply]⟩
  have hc : σ ≠ conj E := fun h => by
    rw [h, hcζ] at hσ
    have h5 : ζ ^ 2 = 1 := mul_left_cancel₀ hζ0 (by linear_combination -hσ)
    have : (2 : E) = 0 := by linear_combination hz4 - (ζ ^ 2 + 1) * h5
    exact two_ne_zero this
  have hok := quarticFields_ok E σ hab h4 h1 h2 hc
  refine ⟨quarticFields E σ, hok, rfl, inferInstanceAs (IsGalois ℚ E), hab, ?_, ?_, ?_⟩
  · rw [← NumberField.not_dvd_discr_iff_isUnramifiedIn E (𝓞 E) (Nat.prime_iff_prime_int.1 (by norm_num)),
      Int.natCast_dvd, IsCyclotomicExtension.Rat.natAbs_discr 8 E]
    have h6 : Nat.primeFactors 8 = {2} := Nat.primeFactors_prime_pow (k := 3) (by norm_num) Nat.prime_two
    have h7 : Nat.totient 8 = 4 := by decide
    rw [h6, h7]
    norm_num
  · haveI : FiniteDimensional ℚ (quarticFields E σ).Kq := Module.finite_of_finrank_pos (by rw [hok.quad]; norm_num)
    haveI : NumberField (quarticFields E σ).Kq := {}
    refine isPrime_eleven _ hok.quad ⟨ζ ^ 2, (mem_Kq E σ _).2 (by rw [map_pow, hσ, neg_sq])⟩ (Subtype.ext ?_)
    change (ζ ^ 2) ^ 2 = -1
    linear_combination hz4
  · refine @ne_conjP_eleven E _ _ (IsCMField.starRing E) (ζ + ζ ^ 3) (by linear_combination (ζ ^ 2 + 2) * hz4) ?_
    change conj E (ζ + ζ ^ 3) = -(ζ + ζ ^ 3)
    rw [map_add, map_pow, hcζ]
    linear_combination (-ζ ^ 5 + ζ) * hz4
end GlobalTheory.GO.EighthRoots
