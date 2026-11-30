-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.bernstein_radius_inversion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:56:07.982124+00:00
-- url     : https://prove2.me/submissions/3fdda57c-cfb9-42da-b369-888782b9a47f

import Mathlib
namespace QuantumOnePCA369.PauliPCA.BIaux
theorem bernstein_inversion (d B α2 δ : ℝ) (hd : 0 < d) (hB : 0 ≤ B) (hα : 0 < α2)
    (hδ : 0 < δ) (hδd : δ ≤ 2 * d) :
    2 * d * Real.exp (-((2 / 3 * B * Real.log (2 * d / δ) + Real.sqrt (2 * α2 * Real.log (2 * d / δ))) ^ 2 / 2)
        / (α2 + B * (2 / 3 * B * Real.log (2 * d / δ) + Real.sqrt (2 * α2 * Real.log (2 * d / δ))) / 3))
      ≤ δ := by
  set L := Real.log (2 * d / δ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  set b := Real.sqrt (2 * α2 * L) with hb
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hbsq : b ^ 2 = 2 * α2 * L := Real.sq_sqrt (by positivity)
  set a := 2 / 3 * B * L with ha
  have ha0 : 0 ≤ a := by positivity
  set t := a + b with ht
  have hD : 0 < α2 + B * t / 3 := by positivity
  have key : L * (α2 + B * t / 3) ≤ t ^ 2 / 2 := by
    have : t ^ 2 = b ^ 2 + a * t + a * b := by rw [ht]; ring
    have e2 : L * (α2 + B * t / 3) = b ^ 2 / 2 + a * t / 2 := by
      rw [hbsq, ha]; ring
    rw [e2, this]
    nlinarith [mul_nonneg ha0 hb0]
  have hq : L ≤ t ^ 2 / 2 / (α2 + B * t / 3) := by
    rw [le_div_iff₀ hD]; linarith
  have hexp : Real.exp (-(t ^ 2 / 2 / (α2 + B * t / 3))) ≤ Real.exp (-L) :=
    Real.exp_le_exp.2 (by linarith)
  have hEL : Real.exp (-L) = δ / (2 * d) := by
    rw [hL, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have h2d : 0 < 2 * d := by positivity
  calc 2 * d * Real.exp (-(t ^ 2 / 2) / (α2 + B * t / 3))
      ≤ 2 * d * (δ / (2 * d)) := by
        rw [neg_div, ← hEL]; exact mul_le_mul_of_nonneg_left hexp h2d.le
    _ = δ := by field_simp
end QuantumOnePCA369.PauliPCA.BIaux
theorem solution :
    ∀ (d B α2 δ : ℝ), 0 < d → 0 ≤ B → 0 < α2 → 0 < δ → δ ≤ 2 * d → 2 * d * Real.exp (-((2 / 3 * B * Real.log (2 * d / δ) + Real.sqrt (2 * α2 * Real.log (2 * d / δ))) ^ 2 / 2) / (α2 + B * (2 / 3 * B * Real.log (2 * d / δ) + Real.sqrt (2 * α2 * Real.log (2 * d / δ))) / 3)) ≤ δ := by
  intro d B α2 δ hd hB hα hδ hδd
  exact QuantumOnePCA369.PauliPCA.BIaux.bernstein_inversion d B α2 δ hd hB hα hδ hδd
