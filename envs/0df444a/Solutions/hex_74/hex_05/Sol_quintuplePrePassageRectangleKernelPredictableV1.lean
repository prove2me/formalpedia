-- Prove2me | solution 1 for quintuplePrePassageRectangleKernelPredictableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:49:48.936329+00:00
-- url     : https://prove2.me/submissions/febafbb4-8fdc-4024-ba11-d1b53261d397

import Theorems.hex_cb.hex_31.Thm_MeasureTheory_StronglyAdapted_isStronglyPredictable_of_leftContinuous
import Theorems.hex_11.hex_6e.Thm_Kyprianou_Ch04_predictableCompensationFromRectangleCounts
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (G : NNReal → Ω → NNReal) (H L : NNReal → Ω → ℝ)
    (hG : IsStronglyPredictable F G) (hH : IsStronglyPredictable F H)
    (hL : IsStronglyPredictable F L)
    (x : ℝ) (At As : Set NNReal) (Au Av Ay : Set ℝ)
    (ht : MeasurableSet At) (hs : MeasurableSet As) (hu : MeasurableSet Au)
    (hv : MeasurableSet Av) (hy : MeasurableSet Ay) :
    Measurable[F.predictable.prod inferInstance] (fun q : (NNReal × Ω) × ℝ =>
      let t := q.1.1
      let g := G t q.1.2
      let high := H t q.1.2
      let d := high - L t q.1.2
      let v := x - high + d
      let u := q.2 - v
      if (t - g) ∈ At ∧ g ∈ As ∧ 0 ≤ high ∧ high ≤ x ∧ 0 ≤ d ∧
          (x - high) ∈ Ay ∧ v ∈ Av ∧ 0 < u ∧ u ∈ Au
      then (1 : ENNReal) else 0) := by
  letI m : MeasurableSpace ((NNReal × Ω) × ℝ) := F.predictable.prod inferInstance
  have hT : IsStronglyPredictable F (fun t (_ : Ω) => t) :=
    StronglyAdapted.isStronglyPredictable_of_leftContinuous
      (by intro t; exact stronglyMeasurable_const) (by intro w t; exact continuous_id.continuousWithinAt)
  have htime : Measurable (fun q : (NNReal × Ω) × ℝ => q.1.1) :=
    (show StronglyMeasurable[F.predictable] (fun p : NNReal × Ω => p.1) from hT).measurable.comp measurable_fst
  have hg : Measurable (fun q : (NNReal × Ω) × ℝ => G q.1.1 q.1.2) :=
    (show StronglyMeasurable[F.predictable] (fun p : NNReal × Ω => G p.1 p.2) from hG).measurable.comp measurable_fst
  have hh : Measurable (fun q : (NNReal × Ω) × ℝ => H q.1.1 q.1.2) :=
    (show StronglyMeasurable[F.predictable] (fun p : NNReal × Ω => H p.1 p.2) from hH).measurable.comp measurable_fst
  have hl : Measurable (fun q : (NNReal × Ω) × ℝ => L q.1.1 q.1.2) :=
    (show StronglyMeasurable[F.predictable] (fun p : NNReal × Ω => L p.1 p.2) from hL).measurable.comp measurable_fst
  have hd := hh.sub hl
  have h_y := hh.const_sub x
  have h_v := h_y.add hd
  have h_u := (measurable_snd : Measurable (fun q : (NNReal × Ω) × ℝ => q.2)).sub h_v
  apply Measurable.ite _ measurable_const measurable_const
  exact (ht.preimage (htime.sub hg)).inter ((hs.preimage hg).inter
    ((measurableSet_le measurable_const hh).inter ((measurableSet_le hh measurable_const).inter
      ((measurableSet_le measurable_const hd).inter ((hy.preimage h_y).inter ((hv.preimage h_v).inter
        ((measurableSet_lt measurable_const h_u).inter (hu.preimage h_u))))))))

