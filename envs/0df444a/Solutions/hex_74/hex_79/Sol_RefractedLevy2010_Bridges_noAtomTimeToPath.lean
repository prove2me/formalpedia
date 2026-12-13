-- Prove2me | solution 1 for RefractedLevy2010.Bridges.noAtomTimeToPath
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:27:07.255166+00:00
-- url     : https://prove2.me/submissions/7350bd9d-354e-4270-b758-299db0298ae6

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Measurable (Function.uncurry U)) (a : ℝ)
    (h : NoOccupationAtom P U a) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), U t.toNNReal ω ≠ a := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hm : Measurable (fun z : ℝ × Ω => U z.1.toNNReal z.2) :=
    hU.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  have hMe : MeasurableSet {z : ℝ × Ω | U z.1.toNNReal z.2 ≠ a} :=
    (hm (measurableSet_singleton a)).compl
  have hae : ∀ᵐ t ∂μ, ∀ᵐ ω ∂P, U t.toNNReal ω ≠ a := by
    filter_upwards [h] with t ht
    exact ae_iff.mpr (by simpa only [not_ne_iff] using ht)
  exact (Measure.ae_ae_comm hMe).mp hae
