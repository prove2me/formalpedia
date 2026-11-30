-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.finiteMarkedEpochCountsFromMarginals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:18:22.383659+00:00
-- url     : https://prove2.me/submissions/1d9f4f8a-08d7-4a6a-9ebd-e07a373326a2

import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Filter Set ProbabilityTheory Function
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Finite-intensity Poisson marginal laws for extended epoch cardinalities imply simultaneous almost sure finiteness on every bounded time interval; the natural-valued count is measurable because the extended count is measurable. -/
theorem solution
    {Ω E : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Ω → NNReal → Option E)
    (B : Set E) (r : NNReal)
    (hMeas : ∀ t : NNReal, ∀ k : Nat, MeasurableSet
      {w | ({u : NNReal | 0 < u ∧ u ≤ t ∧
        ∃ e, Z w u = some e ∧ e ∈ B}).encard = (k : ENat)})
    (hLaw : ∀ t : NNReal, ∀ k : Nat,
      P {w | ({u : NNReal | 0 < u ∧ u ≤ t ∧
        ∃ e, Z w u = some e ∧ e ∈ B}).encard = (k : ENat)} =
      poissonMeasure (t*r) {k}) :
    (∀ᵐ w ∂P, ∀ t : NNReal,
      {u : NNReal | 0 < u ∧ u ≤ t ∧ ∃ e, Z w u = some e ∧ e ∈ B}.Finite) ∧
    (∀ t : NNReal, Measurable (fun w =>
      ({u : NNReal | 0 < u ∧ u ≤ t ∧ ∃ e, Z w u = some e ∧ e ∈ B}).ncard)) := by
  let S (w : Ω) (t : NNReal) : Set NNReal :=
    {u | 0 < u ∧ u ≤ t ∧ ∃ e, Z w u = some e ∧ e ∈ B}
  have hAt (t : NNReal) : ∀ᵐ w ∂P, (S w t).Finite := by
    let C (k : Nat) : Set Ω := {w | (S w t).encard = (k : ENat)}
    have hdis : Pairwise (Disjoint on C) := by
      intro i j hij
      change Disjoint (C i) (C j)
      rw [Set.disjoint_left]
      intro w hi hj
      exact hij (Nat.cast_inj.mp (hi.symm.trans hj))
    have he : {w | (S w t).Finite} = ⋃ k : Nat, C k := by
      ext w
      simp only [mem_ofPred_eq,mem_iUnion,C]
      constructor
      · exact Set.Finite.exists_encard_eq_coe
      · rintro ⟨k,hk⟩
        apply Set.encard_lt_top_iff.mp
        rw [hk]
        exact ENat.natCast_lt_top k
    change {w | (S w t).Finite} ∈ ae P
    rw [he, mem_ae_iff_prob_eq_one (MeasurableSet.iUnion (hMeas t)),
      measure_iUnion hdis (hMeas t)]
    simp only [C,S,hLaw]
    have hP : (⋃ k : Nat, ({k} : Set Nat)) = univ := by ext k; simp
    have hsum := measure_iUnion (μ := poissonMeasure (t*r))
      (fun i j hij => Set.disjoint_singleton.mpr hij)
      (fun k : Nat => measurableSet_singleton k)
    rw [hP,measure_univ] at hsum
    exact hsum.symm
  constructor
  · have hN : ∀ᵐ w ∂P, ∀ k : Nat, (S w k).Finite :=
      ae_all_iff.mpr fun k => hAt k
    filter_upwards [hN] with w hw t
    obtain ⟨k,hk⟩ := exists_nat_ge t
    exact (hw k).subset (fun u hu => ⟨hu.1,hu.2.1.trans hk,hu.2.2⟩)
  · intro t
    have hC : Measurable (fun w => (S w t).encard) := ENat.measurable_iff.mpr (hMeas t)
    exact (measurable_of_countable ENat.toNat).comp hC
