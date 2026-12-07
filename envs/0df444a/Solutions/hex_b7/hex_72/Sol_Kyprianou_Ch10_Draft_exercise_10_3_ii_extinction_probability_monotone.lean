-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_3_ii_extinction_probability_monotone
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T07:23:05.884431+00:00
-- url     : https://prove2.me/submissions/e91a4e4f-d057-404c-a1ca-4a226bd6dcdb

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω), HasBranching Y → ∀ (t : Time) (y : Time),
  0 < y → y ≤ 1 →
  Y.law 1 {ω | Y.process t ω = 0} =
    Y.law y {ω | Y.process t ω = 0} * Y.law (1 - y) {ω | Y.process t ω = 0} ∧
  Y.law 1 {ω | Y.process t ω = 0} ≤
    Y.law y {ω | Y.process t ω = 0} := by
  intro Ω m Y hB t y hy0 hy1
  -- The laws are probability measures, hence S-finite (needed by `prod_prod`).
  haveI := Y.probability y
  haveI := Y.probability (1 - y)
  -- The extinction event is measurable (preimage of the singleton {0}).
  have hmeas : MeasurableSet {ω | Y.process t ω = 0} :=
    (measurableSet_singleton (0 : Mass)).preimage (Y.measurable_coordinate t)
  -- The transition law of {0} is the extinction probability.
  have htrans : ∀ x : Time, transition Y t x {0} = Y.law x {ω | Y.process t ω = 0} := by
    intro x
    have hset : (Y.process t) ⁻¹' ({0} : Set Mass) = {ω | Y.process t ω = 0} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq]
    rw [transition, Measure.map_apply (Y.measurable_coordinate t)
      (measurableSet_singleton (0 : Mass)), hset]
  -- Split 1 = y + (1 - y) and apply the branching property.
  have hsum : y + (1 - y) = 1 := add_tsub_cancel_of_le hy1
  have hsplit : transition Y t 1 {0}
      = (((Y.law y).prod (Y.law (1 - y))).map
          (fun z : Ω × Ω => Y.process t z.1 + Y.process t z.2)) {0} := by
    have h1 : transition Y t 1 {0} = transition Y t (y + (1 - y)) {0} := by
      rw [hsum]
    rw [h1, hB t y (1 - y)]
  -- The sum map is measurable.
  have hmeas_fun : Measurable
      (fun z : Ω × Ω => Y.process t z.1 + Y.process t z.2) :=
    ((Y.measurable_coordinate t).comp measurable_fst).add
      ((Y.measurable_coordinate t).comp measurable_snd)
  -- A sum of nonnegative masses is zero iff both summands are zero.
  have hpre : (fun z : Ω × Ω => Y.process t z.1 + Y.process t z.2) ⁻¹' {0}
      = {ω | Y.process t ω = 0} ×ˢ {ω | Y.process t ω = 0} := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
      Set.mem_setOf_eq]
    constructor
    · intro h
      have ha : Y.process t a = 0 := by
        have hle : Y.process t a ≤ Y.process t a + Y.process t b :=
          le_add_of_nonneg_right zero_le
        rw [h] at hle
        exact le_antisymm hle zero_le
      have hb : Y.process t b = 0 := by
        have hle : Y.process t b ≤ Y.process t a + Y.process t b :=
          le_add_of_nonneg_left zero_le
        rw [h] at hle
        exact le_antisymm hle zero_le
      exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      simp [ha, hb]
  -- Product identity: measure of the product set under the product law.
  have hprod : Y.law 1 {ω | Y.process t ω = 0}
      = Y.law y {ω | Y.process t ω = 0}
        * Y.law (1 - y) {ω | Y.process t ω = 0} := by
    rw [← htrans 1, hsplit, Measure.map_apply hmeas_fun
      (measurableSet_singleton (0 : Mass)), hpre, Measure.prod_prod]
  refine ⟨hprod, ?_⟩
  -- An extinction probability is at most 1.
  have hle1 : Y.law (1 - y) {ω | Y.process t ω = 0} ≤ 1 := by
    haveI := Y.probability (1 - y)
    calc Y.law (1 - y) {ω | Y.process t ω = 0}
        ≤ Y.law (1 - y) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  calc Y.law 1 {ω | Y.process t ω = 0}
      = Y.law y {ω | Y.process t ω = 0}
        * Y.law (1 - y) {ω | Y.process t ω = 0} := hprod
    _ ≤ Y.law y {ω | Y.process t ω = 0} * 1 :=
        mul_le_mul (le_refl _) hle1 zero_le zero_le
    _ = Y.law y {ω | Y.process t ω = 0} := mul_one _
