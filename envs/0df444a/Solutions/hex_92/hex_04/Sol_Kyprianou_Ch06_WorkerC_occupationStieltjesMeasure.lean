-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.occupationStieltjesMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:18:25.707156+00:00
-- url     : https://prove2.me/submissions/9fcdb92c-8dd7-4b63-9d6d-0685ae306946

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The Stieltjes measure of a continuous cumulative occupation clock
is precisely the restriction of the nonatomic chronological measure. -/
theorem solution (mu : Measure NNReal) [NullSingletonClass mu]
    (C : Set NNReal) (hC : MeasurableSet C)
    (A : NNReal → NNReal) (hm : Monotone A) (hc : Continuous A)
    (h0 : A 0 = 0)
    (hA : ∀ t, (A t : ENNReal) = mu (C ∩ Icc 0 t)) :
    ∃ f : StieltjesFunction NNReal, (∀ t, f t = (A t : Real)) ∧
      f.measure + ENNReal.ofReal (A 0 : Real) • Measure.dirac 0 = mu.restrict C := by
  classical
  let f : StieltjesFunction NNReal :=
    ⟨fun t => (A t : Real),fun a b hab => by exact_mod_cast hm hab,
      fun t => NNReal.continuous_coe.continuousAt.comp_continuousWithinAt hc.continuousAt.continuousWithinAt⟩
  refine ⟨f,fun _ => rfl,?_⟩
  rw [h0,NNReal.coe_zero,ENNReal.ofReal_zero,zero_smul,add_zero]
  apply Measure.ext_of_Icc
  intro a b hab
  have hsplit : C ∩ Icc 0 b = (C ∩ Icc 0 a) ∪ (C ∩ Ioc a b) := by
    ext t
    simp only [mem_inter_iff,mem_Icc,mem_Ioc,mem_union]
    constructor
    · rintro ⟨ht,_,htb⟩
      by_cases h : t ≤ a
      · exact Or.inl ⟨ht,zero_le,h⟩
      · exact Or.inr ⟨ht,lt_of_not_ge h,htb⟩
    · rintro (⟨ht,h0,hta⟩ | ⟨ht,hta,htb⟩)
      · exact ⟨ht,h0,hta.trans hab⟩
      · exact ⟨ht,zero_le,htb⟩
  have hd : Disjoint (C ∩ Icc 0 a) (C ∩ Ioc a b) :=
    Set.disjoint_left.mpr (fun t ht hu => (not_lt_of_ge ht.2.2) hu.2.1)
  have hsum := hA b
  rw [hsplit,measure_union hd (hC.inter measurableSet_Ioc),← hA a] at hsum
  have hdiff : mu (C ∩ Ioc a b) = ((A b-A a : NNReal) : ENNReal) := by
    rw [ENNReal.coe_sub]
    exact (ENNReal.sub_eq_of_eq_add (by simp) (by rw [add_comm]; exact hsum)).symm
  have heq : mu (C ∩ Icc a b) = mu (C ∩ Ioc a b) := by
    have hAE : (C ∩ Icc a b : Set NNReal) =ᵐ[mu] (C ∩ Ioc a b : Set NNReal) := by
      have hne : ∀ᵐ t ∂mu, t ≠ a := ae_iff.mpr (by simpa using (measure_singleton a : mu {a} = 0))
      filter_upwards [hne] with t ht
      apply propext
      change (t ∈ C ∧ a ≤ t ∧ t ≤ b) ↔ (t ∈ C ∧ a < t ∧ t ≤ b)
      exact and_congr_right (fun _ => and_congr_left (fun _ => ⟨fun h => lt_of_le_of_ne h (Ne.symm ht),le_of_lt⟩))
    exact measure_congr hAE
  have hfc : Continuous (fun t => f t) := NNReal.continuous_coe.comp hc
  rw [StieltjesFunction.measure_Icc,hfc.continuousAt.continuousWithinAt.leftLim_eq,
    Measure.restrict_apply measurableSet_Icc,inter_comm,heq,hdiff]
  change ENNReal.ofReal ((A b : Real)-(A a : Real)) = _
  rw [← NNReal.coe_sub (hm hab),ENNReal.ofReal_coe_nnreal]
