-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_jump_measure_sigma_finite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:54:08.793612+00:00
-- url     : https://prove2.me/submissions/699d571a-1025-4d7f-bfff-bbd61ab837e3

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) : SigmaFinite T.jumps := by
  let f := fun z : Time => min (1 : Mass) ((z : Mass)^2)
  have hf : Measurable f := measurable_const.min (ENNReal.continuous_coe.measurable.pow_const _)
  let e (n : ℕ) : Mass := ((n+1 : ℕ) : Mass)⁻¹
  have he (n : ℕ) : e n ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp [e])
  have hEt (n : ℕ) : e n ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp [e])
  have hE : Tendsto e atTop (nhds 0) := by
    have hT := ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)
    simpa only [ENNReal.inv_top,e,Function.comp_def] using (tendsto_inv_iff.2 hT)
  let A := fun n : ℕ => {z : Time | e n ≤ f z}
  refine Measure.sigmaFinite_of_countable (μ := T.jumps) ((countable_range A).insert {0}) ?_ ?_
  · intro s hs
    rcases hs with rfl | ⟨n,rfl⟩
    · simp [T.no_zero_atom]
    · exact (meas_ge_le_lintegral_div hf.aemeasurable (he n) (hEt n)).trans_lt
        (ENNReal.div_lt_top T.second_order_integrable.ne (he n))
  · ext z
    refine ⟨fun _ => mem_univ _,fun _ => ?_⟩
    by_cases hz : z = 0
    · exact mem_sUnion.mpr ⟨{0},mem_insert _ _,by simpa⟩
    have hfz : 0 < f z := by
      dsimp [f]
      exact lt_min zero_lt_one (pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hz)))
    obtain ⟨n,hn⟩ := (hE.eventually (Iio_mem_nhds hfz)).exists
    exact mem_sUnion.mpr ⟨A n,mem_insert_of_mem _ (mem_range_self n),hn.le⟩
