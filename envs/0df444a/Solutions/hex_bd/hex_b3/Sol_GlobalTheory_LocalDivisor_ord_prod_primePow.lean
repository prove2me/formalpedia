-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.ord_prod_primePow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:40:31.911084+00:00
-- url     : https://prove2.me/submissions/dae9d9e2-9d60-43a6-9f5f-5584cef02995

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
import Theorems.hex_f4.hex_a7.Thm_GlobalTheory_LocalDivisor_ord_natCast_coprime
import Theorems.hex_2f.hex_fa.Thm_GlobalTheory_LocalDivisor_ord_zpow
import Theorems.hex_f3.hex_7a.Thm_GlobalTheory_LocalDivisor_ord_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls
open scoped Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LocalDivisor
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LocalDivisor
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime)
    (k : ℕ → ℤ) {ℓ₀ : ℕ} (h0 : ℓ₀.Prime) (hm : (ℓ₀ : 𝓞 E) ∈ P.asIdeal) :
    ord P (((∏ ℓ ∈ T, (ℓ : ℚ) ^ k ℓ : ℚ) : E)) = if ℓ₀ ∈ T then k ℓ₀ * ord P (ℓ₀ : E) else 0 := by
  push_cast
  rw [ord_prod P _ _ (fun ℓ hℓ => zpow_ne_zero _ (Nat.cast_ne_zero.2 (hT ℓ hℓ).ne_zero))]
  rw [Finset.sum_congr rfl (g := fun ℓ => if ℓ₀ = ℓ then k ℓ * ord P (ℓ : E) else 0) ?_]
  · rw [Finset.sum_ite_eq]
  intro ℓ hℓ
  rw [ord_zpow P (Nat.cast_ne_zero.2 (hT ℓ hℓ).ne_zero)]
  split_ifs with h
  · subst h; rfl
  · rw [ord_natCast_coprime P h0 hm (by rwa [Nat.prime_dvd_prime_iff_eq h0 (hT ℓ hℓ)]), mul_zero]
end GlobalTheory.LocalDivisor
