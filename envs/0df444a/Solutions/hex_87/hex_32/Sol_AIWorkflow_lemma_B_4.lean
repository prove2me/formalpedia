-- Prove2me | solution 1 for AIWorkflow.lemma_B_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:51:33.543484+00:00
-- url     : https://prove2.me/submissions/b78ef2b8-face-401a-bd3c-1f9e2e3a6027

import Mathlib
import Definitions.hex_f4.hex_30.Def_AIWorkflow_StrategyCurve

open AIWorkflow

open Filter Topology

private theorem slopeCost (T : StrategyCurve) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (strategyCost T) (-strategyGain T x) x := by
  unfold strategyCost strategyGain
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro c _
  rw [show -(T.verifyTime c * T.difficulty c * Real.rpow x (-T.difficulty c - 1)) =
    T.verifyTime c * (-T.difficulty c * Real.rpow x (-T.difficulty c - 1)) by ring]
  exact (Real.hasDerivAt_rpow_const (p := -T.difficulty c) (.inl hx.ne')).const_mul
    (T.verifyTime c)

private theorem jump {n : ℕ} {curves : Fin n → StrategyCurve} {x : ℝ} {a b : Fin n}
    (h : IsReorganizationThreshold curves x a b) :
    strategyGain (curves a) x ≤ strategyGain (curves b) x := by
  obtain ⟨_, hx, eq, δ, hd, _, _, _, right⟩ := h
  have ha := (hasDerivAt_iff_tendsto_slope_left_right.mp (slopeCost (curves a) hx.1)).2
  have hb := (hasDerivAt_iff_tendsto_slope_left_right.mp (slopeCost (curves b) hx.1)).2
  apply neg_le_neg_iff.mp
  apply le_of_tendsto_of_tendsto hb ha
  filter_upwards [Ioo_mem_nhdsGT (show x < x + δ by linarith)] with y hy
  rw [slope_def_field, slope_def_field, eq]
  exact div_le_div_of_nonneg_right (sub_le_sub (right y hy a) le_rfl) (sub_nonneg.mpr hy.1.le)

theorem solution {n : ℕ} (hn : 0 < n) (curves : Fin n → StrategyCurve) :
    (∀ (T : Fin n) (I : Set ℝ), IsRegime curves T I →
      ∀ α ∈ I, ∀ β ∈ I, α ≤ β → strategyGain (curves T) β ≤ strategyGain (curves T) α) ∧
    (∀ (α₀ : ℝ) (below above : Fin n),
      IsReorganizationThreshold curves α₀ below above →
        strategyGain (curves below) α₀ ≤ strategyGain (curves above) α₀) ∧
    (∀ (α₀ : ℝ) (below above : Fin n),
      IsTransversalThreshold curves α₀ below above →
        strategyGain (curves below) α₀ < strategyGain (curves above) α₀) := by
  refine ⟨?_, fun _ _ _ h => jump h, fun _ _ _ h => lt_of_le_of_ne (jump h.1) h.2⟩
  intro T I h x hx y _ hxy
  apply Finset.sum_le_sum
  intro c _
  have hd := (curves T).difficulty_ge_one c
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (h.2.2 x hx).1.1 hxy (by linarith))
    (mul_nonneg ((curves T).verifyTime_pos c).le (by linarith))
