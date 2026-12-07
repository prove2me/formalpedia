-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.extended_clock_inverse_right_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:25:12.104157+00:00
-- url     : https://prove2.me/submissions/432e6881-1b98-460f-8fec-bbfa44143aa9

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-! Clock inversion adapted to extended-valued Chapter 10 clocks from
PaperLib/Probability/BranchingProcess/ContinuousState.lean, §4,
commit 91adefe6461210c45db016e24d90cbff62062886. The PaperLib
contributors' source is Apache-2.0. -/

theorem solution
    (A : Time → Mass) (u : Mass) :
    ContinuousWithinAt (Clock.inverse A) (Ici u) u := by
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with v hv
    refine ha.trans_le (sInf_le_sInf ?_)
    rintro z ⟨hz,hAz⟩
    exact ⟨hz,hv.trans_lt hAz⟩
  · obtain ⟨z,⟨hz,hu⟩,hzb⟩ := sInf_lt_iff.mp hb
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with v hv
    have hle : Clock.inverse A v ≤ z := sInf_le ⟨hz,hv⟩
    exact hle.trans_lt hzb

