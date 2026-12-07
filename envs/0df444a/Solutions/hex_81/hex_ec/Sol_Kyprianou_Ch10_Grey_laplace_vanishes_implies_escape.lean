-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.laplace_vanishes_implies_escape
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:21:12.305831+00:00
-- url     : https://prove2.me/submissions/afa9f7c9-5e8d-472e-ab93-98d8d8821e3f

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω ι : Type} [MeasurableSpace Ω] (Q : Measure Ω)
    (Z : ι → Ω → Mass) (hZ : ∀ t, Measurable (Z t)) (l : Filter ι)
    (hL : Tendsto (fun t => ∫⁻ w, expNegMass 1 (Z t w) ∂Q) l (nhds 0)) (b : Time) :
    Tendsto (fun t => Q {w | Z t w ≤ (b : Mass)}) l (nhds 0) := by
  let c := ENNReal.ofReal (Real.exp (-(b : ℝ)))
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hcT : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hB (t : ι) : Q {w | Z t w ≤ (b : Mass)} ≤ (∫⁻ w, expNegMass 1 (Z t w) ∂Q)/c := by
    let A := {w | Z t w ≤ (b : Mass)}
    have hA : MeasurableSet A := measurableSet_le (hZ t) measurable_const
    apply (ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl hcT)).mpr
    rw [mul_comm,← setLIntegral_const,← lintegral_indicator hA]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw]
      have hF : Z t w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hw
      have hR : (Z t w).toReal ≤ (b : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top hw
      unfold expNegMass
      rw [if_neg hF]
      simp only [NNReal.coe_one,one_mul]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hR))
    · rw [indicator_of_notMem hw]
      exact zero_le
  have hC : c⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc
  have H : Tendsto (fun t => (∫⁻ w, expNegMass 1 (Z t w) ∂Q)/c) l (nhds 0) := by
    simpa [div_eq_mul_inv,Function.comp_def] using
      ENNReal.Tendsto.mul_const hL (Or.inr hC)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _ => zero_le) hB
