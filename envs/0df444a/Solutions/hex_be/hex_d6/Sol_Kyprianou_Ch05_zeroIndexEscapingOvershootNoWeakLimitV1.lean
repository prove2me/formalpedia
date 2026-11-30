-- Prove2me | solution 1 for Kyprianou.Ch05.zeroIndexEscapingOvershootNoWeakLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:42:18.576299+00:00
-- url     : https://prove2.me/submissions/c8497e70-5817-4262-ab70-7a0a8b7e485d

import Theorems.hex_98.hex_97.Thm_Kyprianou_Ch05_boundedExpectationRareEventUpperV1
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Escape of the second coordinate to infinity precludes a probability weak limit. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Real → Ω → Real × Real) (l : Filter Real) [NeBot l]
    (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    (hM : ∀ᶠ x in l, AEMeasurable (Z x) P)
    (hW : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      Tendsto (fun x => ∫ w, f (Z x w) ∂P) l (nhds (∫ z, f z ∂mu)))
    (hTail : ∀ M : Real, 0 < M →
      Tendsto (fun x => (P {w | (Z x w).2 ≤ M}).toReal) l (nhds 0)) : False := by
  let f : Real × Real → Real := fun z => Real.exp (-max z.2 0)
  have hf : Continuous f := by unfold f; fun_prop
  have h01 (z : Real × Real) : 0 ≤ f z ∧ f z ≤ 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩
  have ht : IsBoundedContinuousTest f :=
    ⟨hf,⟨1,zero_le_one,fun z => by rw [abs_of_nonneg (h01 z).1]; exact (h01 z).2⟩⟩
  have hw := hW f ht
  have hpos : 0 < ∫ z, f z ∂mu := by
    apply integral_exp_pos
    apply Integrable.of_bound hf.measurable.aestronglyMeasurable 1
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (h01 z).1]
      exact (h01 z).2
  have hle (M : Real) (hMpos : 0 < M) : (∫ z, f z ∂mu) ≤ Real.exp (-M) := by
    have hh := (hTail M hMpos).add
      (tendsto_const_nhds (x := Real.exp (-M)))
    rw [zero_add] at hh
    apply le_of_tendsto_of_tendsto hw hh
    filter_upwards [hM] with x hx
    let B := {w : Ω | (Z x w).2 ≤ M}
    have hB : NullMeasurableSet B P :=
      (hx.snd).nullMeasurable (measurableSet_Iic : MeasurableSet (Iic M))
    exact Kyprianou.Ch05.boundedExpectationRareEventUpperV1 P (fun w => f (Z x w))
      (hf.measurable.comp_aemeasurable hx) B hB _ (Real.exp_pos _).le
      (Eventually.of_forall fun w => h01 (Z x w))
      (Eventually.of_forall fun w h => Real.exp_le_exp.mpr (by
        have hm : M < (Z x w).2 := lt_of_not_ge h
        linarith [le_max_left ((Z x w).2) 0]))
  have hz : Tendsto (fun M : Real => Real.exp (-M)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h := (le_of_tendsto_of_tendsto
    (tendsto_const_nhds (x := ∫ z, f z ∂mu)) hz
    ((eventually_gt_atTop (0 : Real)).mono fun M hM => hle M hM))
  linarith
