-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateCrossingAmbientMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:02:26.987053+00:00
-- url     : https://prove2.me/submissions/6ac678d2-7efb-47c5-b3a8-f47dbad2458e

import Theorems.hex_74.hex_d1.Thm_Kyprianou_Ch05_bivariateCrossingKernelMeasurableV1
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Basic
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Λ : Type} [MeasurableSpace Λ] (V W : NNReal → Λ → ℝ)
    (hV : Measurable (Function.uncurry V)) (hW : Measurable (Function.uncurry W))
    (η x : ℝ) (T S B A : Set ℝ)
    (hT : MeasurableSet T) (hS : MeasurableSet S) (hB : MeasurableSet B) (hA : MeasurableSet A) :
    Measurable (fun p : Λ × (ℝ × (ℝ × ℝ)) =>
      if 0 < p.2.1 ∧ p.2.2.1 ∈ T ∧ V p.2.1.toNNReal p.1 ∈ S ∧
        x-W p.2.1.toNNReal p.1 ∈ B ∧ W p.2.1.toNNReal p.1+p.2.2.2-x ∈ A ∧
        W p.2.1.toNNReal p.1 ≤ x ∧ x < W p.2.1.toNNReal p.1+p.2.2.2
      then ENNReal.ofReal (Real.exp (-η*p.2.1)) else 0) := by
  have ht : Measurable (fun p : Λ × (ℝ × (ℝ × ℝ)) => p.2.1) := measurable_fst.comp measurable_snd
  have hw0 : Measurable (fun p : Λ × (ℝ × (ℝ × ℝ)) => (p.2.1.toNNReal,p.1)) :=
    (measurable_real_toNNReal.comp ht).prodMk measurable_fst
  have hv := hV.comp hw0
  have hw := hW.comp hw0
  have hz1 : Measurable (fun p : Λ × (ℝ × (ℝ × ℝ)) => p.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hz2 : Measurable (fun p : Λ × (ℝ × (ℝ × ℝ)) => p.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  exact Measurable.ite ((measurableSet_lt measurable_const ht).inter
    ((hT.preimage hz1).inter ((hS.preimage hv).inter
      ((hB.preimage (hw.const_sub x)).inter ((hA.preimage ((hw.add hz2).sub_const x)).inter
        ((measurableSet_le hw measurable_const).inter (measurableSet_lt measurable_const (hw.add hz2))))))))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (ht.const_mul (-η)))) measurable_const
