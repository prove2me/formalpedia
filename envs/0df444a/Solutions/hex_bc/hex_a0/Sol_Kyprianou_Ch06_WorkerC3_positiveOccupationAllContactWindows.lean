-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.positiveOccupationAllContactWindows
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:04:24.67192+00:00
-- url     : https://prove2.me/submissions/cdccbc05-252a-49a2-976f-bd87d3634212

import Theorems.hex_c5.hex_d9.Thm_Kyprianou_Ch06_WorkerC3_positiveOccupationContactWindow
import Mathlib.Topology.Bases
open MeasureTheory Filter Set TopologicalSpace Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Simultaneous support statement on every open time interval. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Iio 0)) :
    ∀ᵐ w ∂P, ∀ a b : NNReal,
      (∃ t ∈ Ioo a b, t ∈ MaximumContactTimes X w) →
      0 < (Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ))))
        (MaximumContactTimes X w ∩ Ioo a b) := by
  obtain ⟨D,hDc,hDd⟩ := exists_countable_dense NNReal
  letI : Countable D := hDc.to_subtype
  have hAll : ∀ᵐ w ∂P, ∀ x y : D,
      (∃ t ∈ Ioo (x:NNReal) (y:NNReal), t ∈ MaximumContactTimes X w) →
      0 < (Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ))))
        (MaximumContactTimes X w ∩ Icc (x:NNReal) (y:NNReal)) :=
    ae_all_iff.mpr (fun x => ae_all_iff.mpr (fun y =>
      WorkerC3.positiveOccupationContactWindow P X hX hirr x y))
  filter_upwards [hAll] with w hw a b h
  obtain ⟨t,ht,hC⟩ := h
  obtain ⟨x,hx,hxD⟩ := hDd.inter_open_nonempty (Ioo a t)
    isOpen_Ioo (nonempty_Ioo.mpr ht.1)
  obtain ⟨y,hy,hyD⟩ := hDd.inter_open_nonempty (Ioo t b)
    isOpen_Ioo (nonempty_Ioo.mpr ht.2)
  have hpos := hw ⟨x,hxD⟩ ⟨y,hyD⟩ ⟨t,⟨hx.2,hy.1⟩,hC⟩
  exact hpos.trans_le (measure_mono (inter_subset_inter_right _
    (fun z hz => ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩)))
