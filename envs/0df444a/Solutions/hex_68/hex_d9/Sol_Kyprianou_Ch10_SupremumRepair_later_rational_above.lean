-- Prove2me | solution 1 for Kyprianou.Ch10.SupremumRepair.later_rational_above
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T02:48:33.933358+00:00
-- url     : https://prove2.me/submissions/a32020a9-d43c-4740-9220-ce1250896cf9

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup upcross extinction)

theorem solution {f : Time → Mass} {t : Time} {z : Mass}
    (hR : ContinuousWithinAt f (Ici t) t) (hz : z < f t) :
    ∃ q : ℚ, t < Real.toNNReal (q : ℝ) ∧ z < f (Real.toNNReal (q : ℝ)) := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hR.eventually (lt_mem_nhds hz))
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + ε by linarith)
  let r := Real.toNNReal (q : ℝ)
  have hr : (r : ℝ) = q := Real.coe_toNNReal _ (t.coe_nonneg.trans hq.le)
  have hrt : t < r := by rw [← NNReal.coe_lt_coe,hr]; exact hq
  have hd : r ∈ Metric.ball t ε := by
    rw [Metric.mem_ball,NNReal.dist_eq,hr,abs_of_nonneg (sub_nonneg.mpr hq.le)]
    linarith
  exact ⟨q,hrt,hball ⟨hd,hrt.le⟩⟩

