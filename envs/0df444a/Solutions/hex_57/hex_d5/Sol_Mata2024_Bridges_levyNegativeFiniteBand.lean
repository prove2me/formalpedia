-- Prove2me | solution 1 for Mata2024.Bridges.levyNegativeFiniteBand
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:48:27.610929+00:00
-- url     : https://prove2.me/submissions/836f395f-7712-4871-91ab-938559dc8634

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (a : ℝ) (ha : a<0) :
    M.ν (Iic a) < ⊤ := by
  let f (z : ℝ) := ENNReal.ofReal (min 1 (z^2))
  let c := f a
  have hf : Measurable f := by fun_prop
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (lt_min zero_lt_one (sq_pos_of_ne_zero ha.ne))
  have hs : Iic a ⊆ {z | c ≤ f z} := by
    intro z hz
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by nlinarith [show z ≤ a from hz]))
  have h : c*M.ν (Iic a) ≤ ∫⁻ z,f z ∂M.ν :=
    (mul_le_mul_of_nonneg_left (measure_mono hs) bot_le).trans (mul_meas_ge_le_lintegral hf c)
  have ht := h.trans_lt M.triplet.2.1
  by_contra! htop
  rw [top_le_iff.mp htop,ENNReal.mul_top hc.ne'] at ht
  exact lt_irrefl _ ht
