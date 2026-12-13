-- Prove2me | solution 1 for ElliottHalberstam.bilinear_largeSieve_dominated
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:28:05.965059+00:00
-- url     : https://prove2.me/submissions/a3613663-4ec1-470d-902e-57f3d0c69499

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling
import Theorems.hex_0c.hex_fe.Thm_ElliottHalberstam_bilinear_largeSieve_characters

open Finset
open ElliottHalberstam
open scoped Classical
theorem solution {Q : ℕ} (hQ : 1 ≤ Q) (D P : ℕ) (a b a' b' : ℕ → ℂ)
    (ha : ∀ d, ‖a' d‖ ≤ ‖a d‖) (hb : ∀ k, ‖b' k‖ ≤ ‖b k‖) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ d ∈ range D, a' d * χ (d : ZMod q)‖ * ‖∑ k ∈ range P, b' k * χ (k : ZMod q)‖ ≤
      √(4 * D + 5 * (Q : ℝ) ^ 2 + 4) * √(4 * P + 5 * (Q : ℝ) ^ 2 + 4) *
        (√(∑ d ∈ range D, ‖a d‖ ^ 2) * √(∑ k ∈ range P, ‖b k‖ ^ 2)) := by
  have h := bilinear_largeSieve_characters hQ 0 0 D P a' b'
  simp only [zero_add, Int.cast_natCast] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine mul_le_mul (Real.sqrt_le_sqrt (sum_le_sum fun d _ ↦ ?_))
    (Real.sqrt_le_sqrt (sum_le_sum fun k _ ↦ ?_)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · exact pow_le_pow_left₀ (norm_nonneg _) (ha d) 2
  · exact pow_le_pow_left₀ (norm_nonneg _) (hb k) 2
