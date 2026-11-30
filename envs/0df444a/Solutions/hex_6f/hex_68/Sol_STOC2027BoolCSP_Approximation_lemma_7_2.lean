-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:55:07.803977+00:00
-- url     : https://prove2.me/submissions/a0764794-2463-443d-8fb0-12e14078d488

import Theorems.hex_fd.hex_15.Thm_STOC2027BoolCSP_Approximation_lemma_7_2_score_factor_error
import Theorems.hex_0b.hex_c6.Thm_STOC2027BoolCSP_Approximation_lemma_7_2_score_factor_machine

open STOC2027BoolCSP.Approximation

theorem solution (k : ℕ) (hk : 5 ≤ k) :
    ∃ (Mach : CoinMachine) (P : Polynomial ℕ), ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℚ),
      (ratToReal B).PosSemidef → (∀ i, B i i = 1) → ∀ μ : ℚ, 0 < μ → μ ≤ 1 →
        ∃ A : Matrix (Fin N) (Fin N) ℚ,
          Mach.HaltsWithin (sqMatCode B ++ ratCode μ) []
            (P.eval (1 + (sqMatCode B ++ ratCode μ).length + precBits μ)) (sqMatCode A) ∧
          opNorm (ratToReal A - psdSqrt (scoreCov k (ratToReal B))) ≤ μ := by
  obtain ⟨Mach, P, hM⟩ := lemma_7_2_score_factor_machine k hk
  exact ⟨Mach, P, fun N B hB hd μ h0 h1 => ⟨scoreFactor k N B μ, hM N B hB hd μ h0 h1,
    by exact_mod_cast lemma_7_2_score_factor_error k hk N B hB hd μ h0 h1⟩⟩
