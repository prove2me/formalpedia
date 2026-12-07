-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.integrated_clock_secant
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:23:28.34073+00:00
-- url     : https://prove2.me/submissions/0c723175-a311-4fe6-b842-44b7f9cee9d4

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_d3.hex_68.Thm_Kyprianou_Ch10_Grey_branching_jump_secants_at_zero
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Ω → Time) (hZ : Measurable Z) (hI : Integrable (fun w => (Z w : ℝ)) μ) :
    Tendsto (fun q : Time =>
      (∫ w, 1 - Real.exp (-((q : ℝ) * (Z w : ℝ))) ∂μ) / (q : ℝ))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds (∫ w, (Z w : ℝ) ∂μ)) := by
  simp_rw [← integral_div]
  apply tendsto_integral_filter_of_dominated_convergence (fun w => (Z w : ℝ))
  · apply Eventually.of_forall
    intro q
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards [eventually_mem_nhdsWithin (a := (0 : Time)) (s := Ioi 0)] with q hq
    apply Eventually.of_forall
    intro w
    have h := (Kyprianou.Ch10.Grey.branching_jump_secants_at_zero (Z w)).2.1 q hq
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  · exact hI
  · exact Eventually.of_forall fun w =>
      (Kyprianou.Ch10.Grey.branching_jump_secants_at_zero (Z w)).2.2
