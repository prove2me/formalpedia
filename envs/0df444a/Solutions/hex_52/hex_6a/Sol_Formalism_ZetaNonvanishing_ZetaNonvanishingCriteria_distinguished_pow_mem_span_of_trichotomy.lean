-- Prove2me | solution 1 for Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria.distinguished_pow_mem_span_of_trichotomy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:30:32.293862+00:00
-- url     : https://prove2.me/submissions/64322f45-be47-4aa2-bf98-3a8a39b73ab2

import Definitions.hex_bf.hex_3a.Def_Formalism_EisensteinCokernelLengths_ExponentChainBound
import Definitions.hex_eb.hex_81.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_DistinguishedPowMemSpanOfTrichotomy
import Theorems.hex_14.hex_4d.Thm_Formalism_ZetaNonvanishing_ZetaNonvanishingCriteria_rel_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZetaNonvanishing Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
namespace Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
theorem _root_.solution {R : Type} [CommRing R] (Q l ε u' w : R) (ℓ b r σ L : ℕ)
    (hterm : ∀ k ≤ (ℓ - 1) * r, L ≤ σ + k ∨
      (1 ≤ r ∧ b ≤ (ℓ - 1) * r + ℓ * ((ℓ - 1) * r - k)) ∨
        L + b + 1 ≤ σ + k + r + ((ℓ - 1) * r + ℓ * ((ℓ - 1) * r - k)) + 1) :
    l ^ σ * (w * (Q - l) * Q ^ (ℓ - 1) * (l * ε + u' * Q ^ ℓ) ^ (ℓ - 1)) ^ r ∈
      Ideal.span {l ^ L, (Q - l) * Q ^ b} := by
  obtain ⟨n, hn⟩ : ∃ n, n = (ℓ - 1) * r := ⟨_, rfl⟩
  rw [← hn] at hterm
  have h1 : ∀ P : R, l ^ σ * (w * (Q - l) * Q ^ (ℓ - 1) * P ^ (ℓ - 1)) ^ r =
      w ^ r * (l ^ σ * (Q - l) ^ r * Q ^ n * P ^ n) := by
    intro P
    rw [hn, pow_mul, pow_mul, mul_pow, mul_pow, mul_pow]
    ring
  rw [h1, add_pow, Finset.mul_sum, Finset.mul_sum]
  apply Ideal.sum_mem
  intro k hk
  have hk' : k ≤ n := by simp at hk; omega
  have e : l ^ σ * (Q - l) ^ r * Q ^ n * ((l * ε) ^ k * (u' * Q ^ ℓ) ^ (n - k) * (n.choose k : R)) =
      (ε ^ k * u' ^ (n - k) * (n.choose k : R)) *
        (l ^ (σ + k) * (Q - l) ^ r * Q ^ (n + ℓ * (n - k))) := by
    rw [mul_pow, mul_pow, ← pow_mul, pow_add, pow_add]
    ring
  rw [e]
  have key := rel_key (Q - l) l 1 b L (n + ℓ * (n - k)) r (σ + k) (by
    have := hterm k hk'
    omega)
  rw [sub_add_cancel, pow_one] at key
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ key)
end Formalism.ZetaNonvanishing.ZetaNonvanishingCriteria
