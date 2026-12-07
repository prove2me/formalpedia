-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.a3_0d_hascumulant_extraction
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T07:38:53.886162+00:00
-- url     : https://prove2.me/submissions/e22adf7d-2422-4214-ac8b-5cfe8431086d

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_f7.hex_ed.Thm_Kyprianou_Ch10_Draft_a3_0a_laplace_pos_le_one
import Theorems.hex_c0.hex_3d.Thm_Kyprianou_Ch10_Draft_a3_0b_log_additive_antitone
import Theorems.hex_ff.hex_93.Thm_Kyprianou_Ch10_Draft_a3_0c_monotone_additive_linear
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

/-- A3-0d: HasCumulant extraction. `v := -log L(1) ≥ 0` by A3-0a; linearity
of `x ↦ -log L(x)` is A3-0b + A3-0c, giving `L(x).toReal = exp (-x·v)`;
both sides are then `ENNReal.ofReal (exp (-x·v))`, using
`Real.toNNReal v = v` (as `v ≥ 0`) and `(x : Mass).toReal = (x : ℝ)`. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hCd : HasCadlagPaths Y) (hC : ConservativePopulation Y) :
    HasCumulant Y (fun t θ => Real.toNNReal (-Real.log (laplace Y 1 t θ).toReal)) := by
  intro x t θ
  set v : ℝ := -Real.log (laplace Y 1 t θ).toReal with hv
  have h0a := Draft.a3_0a_laplace_pos_le_one Y hB hM hCd hC
  have h0b := Draft.a3_0b_log_additive_antitone Y hB hM hCd hC t θ
  have hpos : ∀ z : Time, 0 < laplace Y z t θ := fun z => (h0a.1 z t θ).1
  have hle : ∀ z : Time, laplace Y z t θ ≤ 1 := fun z => (h0a.1 z t θ).2
  have hposR : ∀ z : Time, 0 < (laplace Y z t θ).toReal := by
    intro z
    exact ENNReal.toReal_pos (hpos z).ne' ((hle z).trans_lt ENNReal.one_lt_top).ne
  have hleR : ∀ z : Time, (laplace Y z t θ).toReal ≤ 1 := by
    intro z
    have h := ENNReal.toReal_mono ENNReal.one_ne_top (hle z)
    simpa using h
  have hv0 : 0 ≤ v := by
    rw [hv]
    have hlog : Real.log (laplace Y 1 t θ).toReal ≤ 0 :=
      Real.log_nonpos (hposR 1).le (hleR 1)
    linarith
  have hlin : -Real.log (laplace Y x t θ).toReal = (x : ℝ) * v := by
    have h := Draft.a3_0c_monotone_additive_linear
      (fun z : Time => -Real.log (laplace Y z t θ).toReal) h0b.1 h0b.2.1 x
    exact h
  have hexp : (laplace Y x t θ).toReal = Real.exp (-((x : ℝ) * v)) := by
    have hlog : Real.log (laplace Y x t θ).toReal = -((x : ℝ) * v) := by linarith [hlin]
    rw [← hlog]
    exact (Real.exp_log (hposR x)).symm
  have hL : laplace Y x t θ = ENNReal.ofReal (Real.exp (-((x : ℝ) * v))) := by
    rw [← hexp]
    exact (ENNReal.ofReal_toReal ((hle x).trans_lt ENNReal.one_lt_top |>.ne)).symm
  have hR : expNegMass (Real.toNNReal v) (x : Mass) =
      ENNReal.ofReal (Real.exp (-((x : ℝ) * v))) := by
    unfold expNegMass
    rw [if_neg ENNReal.coe_ne_top, Real.coe_toNNReal' v, max_eq_left hv0,
      ENNReal.coe_toReal, mul_comm]
  rw [hL, hR]
