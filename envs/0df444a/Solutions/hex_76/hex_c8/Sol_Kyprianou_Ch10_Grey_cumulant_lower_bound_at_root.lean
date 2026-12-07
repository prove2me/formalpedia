-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.cumulant_lower_bound_at_root
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:04:36.908325+00:00
-- url     : https://prove2.me/submissions/127f623b-2fad-4982-8313-6da96e0a4f43

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_07.hex_89.Thm_Kyprianou_Ch10_Grey_cumulant_cannot_cross_linear_root_barrier
import Mathlib.Analysis.Convex.Slope

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (r : Time)
    (h0 : Mechanism.psi T r = 0) (t : Time) :
    ∀ᶠ θ : Time in atTop, (r : ℝ) ≤ u (t : ℝ) θ := by
  let b : Time := r + 1
  have hb : (b : ℝ) = (r : ℝ) + 1 := by simp [b]
  have hrb : (r : ℝ) < (b : ℝ) := by rw [hb]; linarith
  let C := Mechanism.psi T b
  have hconv := (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.2
  have hlinear (v : ℝ) (hv : v ∈ Icc (r : ℝ) (b : ℝ)) :
      Mechanism.psi T (Real.toNNReal v) ≤ C * (v - (r : ℝ)) := by
    rcases eq_or_lt_of_le hv.1 with he | he
    · simp [← he,h0]
    rcases eq_or_lt_of_le hv.2 with he' | he'
    · rw [he',Real.toNNReal_coe,hb]
      dsimp [C]
      linarith
    have h := hconv.secant_mono_aux1 (x := (r : ℝ)) (z := (b : ℝ))
      r.coe_nonneg b.coe_nonneg he he'
    rw [Real.toNNReal_coe, Real.toNNReal_coe, h0, mul_zero, zero_add] at h
    have heq : (b : ℝ) - (r : ℝ) = 1 := by rw [hb]; ring
    rw [heq,one_mul,mul_comm] at h
    exact h
  filter_upwards [eventually_ge_atTop b] with θ hθ
  exact (Kyprianou.Ch10.Grey.cumulant_cannot_cross_linear_root_barrier
    T u hu θ t.coe_nonneg hrb (by exact_mod_cast hθ) hlinear).le
