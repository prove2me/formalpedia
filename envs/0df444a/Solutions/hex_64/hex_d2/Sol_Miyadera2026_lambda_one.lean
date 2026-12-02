-- Prove2me | solution 1 for Miyadera2026.lambda_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T16:57:43.814482+00:00
-- url     : https://prove2.me/submissions/9b2699aa-60ea-4c7d-92bf-ca16b0d838c0

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

set_option autoImplicit false

open Miyadera2026

theorem solution (θ : ℝ) (hθ : |θ| ≤ Real.pi / 2) :
    ∃! l : ℝ, 0 < l ∧ l ^ 4 - l ^ 2 - 2 * Real.cos θ * l - 1 = 0 ∧
      (∀ x, l < x → 0 < x ^ 4 - x ^ 2 - 2 * Real.cos θ * x - 1) ∧
      (∀ x, 0 ≤ x → x < l → x ^ 4 - x ^ 2 - 2 * Real.cos θ * x - 1 < 0) ∧
      (θ = 0 → l = phi) := by
  let p (x : ℝ) := x ^ 4 - x ^ 2 - 2 * Real.cos θ * x - 1
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc (abs_le.mp hθ)
  have hc' := Real.cos_le_one θ
  have hneg (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : p x < 0 := by
    have h4 : x ^ 4 ≤ x ^ 2 := by
      rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (pow_le_one₀ hx hx1 (n := 2)) (sq_nonneg x)
    dsimp [p]
    nlinarith only [h4, mul_nonneg hc hx]
  have hm : StrictMonoOn p (Set.Ici 1) := by
    intro x hx y hy hxy
    change 1 ≤ x at hx
    change 1 ≤ y at hy
    have hb : 1 ≤ y ^ 2 + x ^ 2 - 1 := by
      linarith only [one_le_pow₀ hx (n := 2), one_le_pow₀ hy (n := 2)]
    have hf : 0 < (y + x) * (y ^ 2 + x ^ 2 - 1) - 2 * Real.cos θ := by
      apply sub_pos.mpr
      calc
        2 * Real.cos θ ≤ 2 := by linarith only [hc']
        _ < y + x := by linarith only [hx, hxy]
        _ ≤ (y + x) * (y ^ 2 + x ^ 2 - 1) :=
          le_mul_of_one_le_right (by linarith only [hx, hy]) hb
    apply sub_pos.mp
    rw [show p y - p x =
      (y - x) * ((y + x) * (y ^ 2 + x ^ 2 - 1) - 2 * Real.cos θ) by
        dsimp [p]
        ring]
    exact mul_pos (sub_pos.mpr hxy) hf
  have hp2 : 0 < p 2 := by
    norm_num [p]
    linarith only [hc']
  have hp : Continuous p := by dsimp [p]; fun_prop
  obtain ⟨l, hl, hpl⟩ := intermediate_value_Icc
    (by norm_num : (1 : ℝ) ≤ 2) hp.continuousOn
    (show 0 ∈ Set.Icc (p 1) (p 2) from ⟨(hneg 1 (by norm_num) le_rfl).le, hp2.le⟩)
  have hl1 : 1 ≤ l := hl.1
  refine ⟨l, ⟨by linarith only [hl1], hpl, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simpa only [hpl] using hm hl1 (hl1.trans hx.le) hx
  · intro x hx hxl
    by_cases hx1 : 1 ≤ x
    · simpa only [hpl] using hm hx1 hl1 hxl
    · exact hneg x hx (le_of_not_ge hx1)
  · intro hθ0
    have hφ : p phi = 0 := by
      dsimp [p]
      rw [hθ0, Real.cos_zero]
      have hsq : phi ^ 2 = phi + 1 := Real.goldenRatio_sq
      linear_combination (phi ^ 2 + phi + 1) * hsq
    exact hm.injOn hl1 (show 1 ≤ phi from Real.one_lt_goldenRatio.le) (hpl.trans hφ.symm)
  · intro y hy
    have hy1 : 1 ≤ y := le_of_not_gt fun h => (hneg y hy.1.le h.le).ne hy.2.1
    exact hm.injOn hy1 hl1 (hy.2.1.trans hpl.symm)
