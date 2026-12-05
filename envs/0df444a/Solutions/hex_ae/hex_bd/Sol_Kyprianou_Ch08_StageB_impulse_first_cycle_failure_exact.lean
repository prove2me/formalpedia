-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.impulse_first_cycle_failure_exact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:25:11.197408+00:00
-- url     : https://prove2.me/submissions/ff9fb4f7-e18a-4dac-8de2-3dff00bc1827

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_8f.hex_af.Thm_Kyprianou_Ch08_StageB_sup_impulse_reserve_in_stage
import Theorems.hex_26.hex_d5.Thm_Kyprianou_Ch08_StageB_strict_ruin_clock_truncated_agrees_before_horizon
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (q θ x a d : ℝ) (hd : 0 < d)
    (h : tauMinus (shifted X (a - x)) 0 w < tauPlus X (x + d) w) :
    supImpulseRuin X x a d w = tauMinus (shifted X (a - x)) 0 w ∧
    supImpulsePayoff X q θ x a d w =
      Real.exp (-θ * a) * strictDownTiltedCyclePayoff X q θ (a - x) (a + d) w := by
  let Y := shifted X (a - x)
  let U := tauPlus X (x + d) w
  let L := tauMinus Y 0 w
  let R := supImpulseReserve X x a d
  have hY (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < U) : R t w = Y t w := by
    have he := sup_impulse_reserve_in_stage X w x a d hd t 0 (Or.inl rfl)
      (by simpa [U] using ht)
    simpa [R,Y,shifted] using he
  have htr := strict_ruin_clock_truncated_agrees_before_horizon R Y w U 0 hY
  change min (supImpulseRuin X x a d w) U = min L U at htr
  have hl : L < U := h
  rw [min_eq_left hl.le] at htr
  have hL : supImpulseRuin X x a d w = L := by
    by_cases hp : supImpulseRuin X x a d w ≤ U
    · rwa [min_eq_left hp] at htr
    · rw [min_eq_right (le_of_not_ge hp)] at htr
      exact (hl.ne htr.symm).elim
  refine ⟨hL, ?_⟩
  have hU : tauPlus Y (a+d) w = U := by
    unfold U Y tauPlus shifted
    congr 1
    ext k
    constructor <;> rintro ⟨t, ht, htk, hx⟩ <;> exact ⟨t, ht, htk, by linarith⟩
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (hl.trans_le le_top).ne
  have htU : (t : WithTop ℝ≥0) < U := ht ▸ hl
  have h1 : tauMinus (shifted X (a - x)) 0 w = (t : WithTop ℝ≥0) := ht.symm
  have h2 : supImpulseRuin X x a d w = (t : WithTop ℝ≥0) := hL.trans ht.symm
  have hLt : tauMinus (shifted X (a - x)) 0 w < tauPlus (shifted X (a - x)) (a+d) w := by
    change L < tauPlus Y (a+d) w
    exact hU.symm ▸ hl
  have hRt : supImpulseReserve X x a d t w = shifted X (a - x) t w := hY t htU
  have hLt' : (t : WithTop ℝ≥0) < tauPlus (shifted X (a - x)) (a+d) w := h1 ▸ hLt
  simp only [supImpulsePayoff, strictDownTiltedCyclePayoff, h1,h2,hLt', if_pos,
    hRt, ← Real.exp_add]
  congr 1
  ring
