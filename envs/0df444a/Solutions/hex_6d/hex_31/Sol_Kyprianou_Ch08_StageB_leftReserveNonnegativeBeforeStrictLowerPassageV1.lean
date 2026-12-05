-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.leftReserveNonnegativeBeforeStrictLowerPassageV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:47:52.375972+00:00
-- url     : https://prove2.me/submissions/5a37291a-a590-4f7f-8595-97c3337b47c3

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} (Y : ℝ≥0 → Ω → ℝ) (w : Ω) (t : ℝ≥0) (v : ℝ)
    (hL : IsLeftLimit Y t w v)
    (hBefore : (t : WithTop ℝ≥0) ≤ tauMinus Y 0 w) :
    0 ≤ v := by
  let _ : (𝓝[<] t : Filter ℝ≥0).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hL.1⟩
  apply ge_of_tendsto hL.2
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hL.1)] with u hut hu
  change u < t at hut
  change 0 < u at hu
  apply le_of_not_gt
  intro hneg
  have hm : (u : WithTop ℝ≥0) ∈
      {s : WithTop ℝ≥0 | ∃ r : ℝ≥0, 0 < r ∧ (r : WithTop ℝ≥0) = s ∧ Y r w < 0} :=
    ⟨u,hu,rfl,hneg⟩
  exact (not_lt_of_ge (hBefore.trans (sInf_le hm))) (WithTop.coe_lt_coe.mpr hut)
