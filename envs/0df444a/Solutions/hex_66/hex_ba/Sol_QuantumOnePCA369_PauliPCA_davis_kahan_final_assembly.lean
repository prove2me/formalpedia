-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.davis_kahan_final_assembly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:34.385202+00:00
-- url     : https://prove2.me/submissions/c66f1791-ac94-4a53-888d-46345d4a8bb5

import Mathlib
namespace QuantumOnePCA369.PauliPCA.FAaux
theorem final_assembly (I a Δ e : ℝ) (hI0 : 0 ≤ I) (hI1 : I ≤ 1) (ha : 0 ≤ a) (hΔ : 0 < Δ)
    (he : 0 ≤ e)
    (hroot : a < Δ → Real.sqrt I ≤ Real.sqrt (a / Δ) + 2 * e / (Δ - a)) :
    I ≤ 2 * a / Δ + 32 * e ^ 2 / Δ ^ 2 := by
  have hq : 0 ≤ 32 * e ^ 2 / Δ ^ 2 := by positivity
  by_cases hc : Δ ≤ 2 * a
  · have : 1 ≤ 2 * a / Δ := by rw [le_div_iff₀ hΔ]; linarith
    linarith
  · push Not at hc
    have hlt : a < Δ := by linarith
    have hD : Δ / 2 < Δ - a := by linarith
    have hb : 2 * e / (Δ - a) ≤ 4 * e / Δ := by
      rw [div_le_div_iff₀ (by linarith) hΔ]; nlinarith
    have hr := (hroot hlt).trans (by linarith : Real.sqrt (a / Δ) + 2 * e / (Δ - a) ≤
      Real.sqrt (a / Δ) + 4 * e / Δ)
    have hs0 : 0 ≤ Real.sqrt I := Real.sqrt_nonneg I
    have hsq : I ≤ (Real.sqrt (a / Δ) + 4 * e / Δ) ^ 2 := by
      rw [← Real.sq_sqrt hI0]; exact pow_le_pow_left₀ hs0 hr 2
    have hsa : Real.sqrt (a / Δ) ^ 2 = a / Δ := Real.sq_sqrt (by positivity)
    have hexp : (Real.sqrt (a / Δ) + 4 * e / Δ) ^ 2 ≤ 2 * (a / Δ) + 2 * (4 * e / Δ) ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (a / Δ) - 4 * e / Δ)]
    have h4 : 2 * (4 * e / Δ) ^ 2 = 32 * e ^ 2 / Δ ^ 2 := by field_simp; ring
    have h5 : 2 * (a / Δ) = 2 * a / Δ := by ring
    linarith
end QuantumOnePCA369.PauliPCA.FAaux
theorem solution :
    ∀ (I a Δ e : ℝ), 0 ≤ I → I ≤ 1 → 0 ≤ a → 0 < Δ → 0 ≤ e → (a < Δ → Real.sqrt I ≤ Real.sqrt (a / Δ) + 2 * e / (Δ - a)) → I ≤ 2 * a / Δ + 32 * e ^ 2 / Δ ^ 2 := by
  intro I a Δ e hI0 hI1 ha hΔ he hroot
  exact QuantumOnePCA369.PauliPCA.FAaux.final_assembly I a Δ e hI0 hI1 ha hΔ he hroot
