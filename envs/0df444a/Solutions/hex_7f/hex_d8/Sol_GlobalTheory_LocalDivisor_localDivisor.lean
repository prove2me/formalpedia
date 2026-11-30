-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.localDivisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:18:17.445468+00:00
-- url     : https://prove2.me/submissions/eb74f855-4956-4641-a929-f31fdf15b91d

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
import Theorems.hex_15.hex_ec.Thm_GlobalTheory_LocalDivisor_exists_prime_mem
import Theorems.hex_cb.hex_5b.Thm_GlobalTheory_LocalDivisor_prime_eq_of_mem
import Theorems.hex_a9.hex_7a.Thm_GlobalTheory_LocalDivisor_ord_ratCast
import Theorems.hex_a5.hex_50.Thm_GlobalTheory_LocalDivisor_ord_finite
import Theorems.hex_bd.hex_b3.Thm_GlobalTheory_LocalDivisor_ord_prod_primePow
import Theorems.hex_54.hex_82.Thm_GlobalTheory_LocalDivisor_ord_eq_local
import Theorems.hex_5f.hex_28.Thm_GlobalTheory_FixNormCls_mem_primeMap
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls
open scoped Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LocalDivisor
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LocalDivisor
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (τ : E ≃+* E), (∀ x, τ (τ x) = x) →
    ∀ (S : Finset ℕ) (l : E), l ≠ 0 → τ l = l →
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ S → ∃ (c : ℚ) (a : E), c ≠ 0 ∧ a ≠ 0 ∧ ∃ d : ℕ, ¬ ℓ ∣ d ∧
      IsIntegral ℤ ((d : E) * (l * ((c : E) * a * τ a)⁻¹)) ∧
      IsIntegral ℤ ((d : E) * ((c : E) * a * τ a) * l⁻¹)) →
    ∃ (c : ℚ) (f : HeightOneSpectrum (𝓞 E) → ℤ), c ≠ 0 ∧ (Function.support f).Finite ∧
      ∀ P : HeightOneSpectrum (𝓞 E), (∀ ℓ ∈ S, ℓ.Prime → ((ℓ : 𝓞 E) ∉ P.asIdeal)) →
        ord P l = ord P (c : E) + f P + f (primeMap τ P) := by
  intro E _ _ τ hτ S l hl _ H
  choose! cc aa hc0 ha0 dd hdd hI1 hI2 using H
  let rc : HeightOneSpectrum (𝓞 E) → ℕ := fun P => Classical.choose (exists_prime_mem P)
  have rc_prime : ∀ P, (rc P).Prime := fun P => (Classical.choose_spec (exists_prime_mem P)).1
  have rc_mem : ∀ P, ((rc P : ℕ) : 𝓞 E) ∈ P.asIdeal :=
    fun P => (Classical.choose_spec (exists_prime_mem P)).2
  have rc_map : ∀ P, rc (primeMap τ P) = rc P := fun P =>
    prime_eq_of_mem (primeMap τ P) (rc_prime _) (rc_prime P) (rc_mem _)
      (by rw [mem_primeMap, map_natCast]; exact rc_mem P)
  let T : Finset ℕ := (ord_finite l).toFinset.image rc
  have hT : ∀ ℓ ∈ T, ℓ.Prime := by
    intro ℓ hℓ
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hℓ
    exact rc_prime P
  let k : ℕ → ℤ := fun ℓ => padicValRat ℓ (cc ℓ)
  let f : HeightOneSpectrum (𝓞 E) → ℤ := fun P => if rc P ∈ T then ord P (aa (rc P)) else 0
  refine ⟨∏ ℓ ∈ T, (ℓ : ℚ) ^ k ℓ, f, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun ℓ hℓ => zpow_ne_zero _ (Nat.cast_ne_zero.2 (hT ℓ hℓ).ne_zero)
  · refine (Set.Finite.biUnion T.finite_toSet fun ℓ _ => ord_finite (aa ℓ)).subset ?_
    intro P hP
    simp only [Function.mem_support, f] at hP
    split_ifs at hP with h
    · simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_coe]
      exact ⟨rc P, h, hP⟩
    · exact absurd rfl hP
  · intro P hPS
    have hS : rc P ∉ S := fun h => hPS _ h (rc_prime P) (rc_mem P)
    rw [ord_prod_primePow P T hT k (rc_prime P) (rc_mem P)]
    have hfτ : f (primeMap τ P) = if rc P ∈ T then ord (primeMap τ P) (aa (rc P)) else 0 := by
      simp only [f, rc_map]
    rw [hfτ]
    simp only [f]
    split_ifs with h
    · rw [ord_eq_local τ hτ P (rc_prime P) (rc_mem P) hl (hc0 _ (rc_prime P) hS) (ha0 _ (rc_prime P) hS)
        (hdd _ (rc_prime P) hS) (hI1 _ (rc_prime P) hS) (hI2 _ (rc_prime P) hS),
        ord_ratCast P (rc_prime P) (rc_mem P) (hc0 _ (rc_prime P) hS)]
    · simp only [add_zero]
      by_contra hne
      exact h (Finset.mem_image.2 ⟨P, (ord_finite l).mem_toFinset.2 hne, rfl⟩)
end GlobalTheory.LocalDivisor
