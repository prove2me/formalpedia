-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.ord_eq_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:40:27.910335+00:00
-- url     : https://prove2.me/submissions/74e56f0f-8060-4f88-8a02-cf1ccdf53610

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
import Theorems.hex_a8.hex_f3.Thm_GlobalTheory_LocalDivisor_ord_nonneg_of_isIntegral
import Theorems.hex_f4.hex_a7.Thm_GlobalTheory_LocalDivisor_ord_natCast_coprime
import Theorems.hex_76.hex_3c.Thm_GlobalTheory_LocalDivisor_ord_primeMap_symm
import Theorems.hex_41.hex_b3.Thm_GlobalTheory_FixNormCls_ord_inv
import Theorems.hex_6e.hex_4a.Thm_GlobalTheory_FixNormCls_ord_mul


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
theorem _root_.solution (τ : E ≃+* E) (hτ : ∀ x, τ (τ x) = x) (P : HeightOneSpectrum (𝓞 E))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hP : (ℓ : 𝓞 E) ∈ P.asIdeal) {l : E} (hl : l ≠ 0) {c : ℚ} {a : E}
    (hc : c ≠ 0) (ha : a ≠ 0) {d : ℕ} (hd : ¬ ℓ ∣ d)
    (h1 : IsIntegral ℤ ((d : E) * (l * ((c : E) * a * τ a)⁻¹)))
    (h2 : IsIntegral ℤ ((d : E) * ((c : E) * a * τ a) * l⁻¹)) :
    ord P l = ord P (c : E) + ord P a + ord (primeMap τ P) a := by
  have hd0 : (d : E) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hd (dvd_zero _))
  have hc0 : (c : E) ≠ 0 := Rat.cast_ne_zero.2 hc
  have hta : τ a ≠ 0 := (map_ne_zero τ).2 ha
  have hy : (c : E) * a * τ a ≠ 0 := mul_ne_zero (mul_ne_zero hc0 ha) hta
  have o1 := ord_nonneg_of_isIntegral P h1
  have o2 := ord_nonneg_of_isIntegral P h2
  rw [ord_mul P hd0 (mul_ne_zero hl (inv_ne_zero hy)), ord_mul P hl (inv_ne_zero hy), ord_inv] at o1
  rw [ord_mul P (mul_ne_zero hd0 hy) (inv_ne_zero hl), ord_mul P hd0 hy, ord_inv] at o2
  have hdz : ord P (d : E) = 0 := ord_natCast_coprime P hℓ hP hd
  have hyv : ord P ((c : E) * a * τ a) = ord P (c : E) + ord P a + ord (primeMap τ P) a := by
    rw [ord_mul P (mul_ne_zero hc0 ha) hta, ord_mul P hc0 ha, ord_primeMap_symm τ hτ]
  linarith
end GlobalTheory.LocalDivisor
