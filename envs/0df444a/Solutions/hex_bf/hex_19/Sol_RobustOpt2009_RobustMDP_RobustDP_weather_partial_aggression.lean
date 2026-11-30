-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.weather_partial_aggression
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:52:46.759956+00:00
-- url     : https://prove2.me/submissions/fee7af28-458b-4cb0-b931-a13affed2364

import Mathlib

theorem solution (png pnb δg δb ξ : ℝ) (hδg0 : 0 ≤ δg) (hδg1 : δg ≤ png)
    (hδg2 : δg ≤ 1 - png) (hδb0 : 0 ≤ δb) (hδb1 : δb ≤ pnb) (hδb2 : δb ≤ 1 - pnb)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (v : Fin 2 → ℝ) (hv : v 0 ≤ v 1) :
    let Ug : Set (Fin 2 → ℝ) := {p | |p 0 - png| ≤ δg ∧ p 1 = 1 - p 0}
    let Ub : Set (Fin 2 → ℝ) := {p | |p 1 - pnb| ≤ δb ∧ p 0 = 1 - p 1}
    let rg : Fin 2 → ℝ := ![png - ξ * δg, 1 - (png - ξ * δg)]
    let rb : Fin 2 → ℝ := ![1 - (pnb + ξ * δb), pnb + ξ * δb]
    rg ∈ Ug ∧ rb ∈ Ub ∧
    ∑ j, rg j * v j = (png * v 0 + (1 - png) * v 1) + ξ * δg * (v 1 - v 0) ∧
    ∑ j, rb j * v j = ((1 - pnb) * v 0 + pnb * v 1) + ξ * δb * (v 1 - v 0) ∧
    (png * v 0 + (1 - png) * v 1 ≤ ∑ j, rg j * v j ∧
      ∑ j, rg j * v j ≤ (png - δg) * v 0 + (1 - (png - δg)) * v 1) ∧
    ((1 - pnb) * v 0 + pnb * v 1 ≤ ∑ j, rb j * v j ∧
      ∑ j, rb j * v j ≤ (1 - (pnb + δb)) * v 0 + (pnb + δb) * v 1) := by
  intro Ug Ub rg rb
  have hg : ∑ j, rg j * v j = (png * v 0 + (1 - png) * v 1) + ξ * δg * (v 1 - v 0) := by
    simp [rg, Fin.sum_univ_two]; ring
  have hb : ∑ j, rb j * v j = ((1 - pnb) * v 0 + pnb * v 1) + ξ * δb * (v 1 - v 0) := by
    simp [rb, Fin.sum_univ_two]; ring
  have hd : 0 ≤ v 1 - v 0 := by linarith
  have hξg : ξ * δg ≤ δg := by nlinarith
  have hξb : ξ * δb ≤ δb := by nlinarith
  have hξg0 : 0 ≤ ξ * δg := mul_nonneg hξ0 hδg0
  have hξb0 : 0 ≤ ξ * δb := mul_nonneg hξ0 hδb0
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hg, hb, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [rg, Matrix.cons_val_zero]
    rw [show png - ξ * δg - png = -(ξ * δg) by ring, abs_neg, abs_of_nonneg hξg0]; exact hξg
  · simp [rg]
  · simp only [rb, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show pnb + ξ * δb - pnb = ξ * δb by ring, abs_of_nonneg hξb0]; exact hξb
  · simp [rb]
  · rw [hg]; nlinarith [mul_nonneg hξg0 hd]
  · rw [hg]; nlinarith [mul_le_mul_of_nonneg_right hξg hd]
  · rw [hb]; nlinarith [mul_nonneg hξb0 hd]
  · rw [hb]; nlinarith [mul_le_mul_of_nonneg_right hξb hd]
