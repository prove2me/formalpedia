-- Prove2me | solution 1 for BilateralRegret.lemma_1_eq2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T13:57:12.355033+00:00
-- url     : https://prove2.me/submissions/04493e54-4a9b-4cb1-8cd9-9f85d297a826

import Mathlib
import Definitions.hex_34.hex_b9.Def_BilateralRegret_GFT

open MeasureTheory

namespace BilateralRegretLemma1Eq2

open BilateralRegret

lemma swap_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a c : ℝ) (A : Set (ℝ × Ω)) (hA : MeasurableSet A) :
    ∫ l in Set.Icc a c, P.real {ω | (l, ω) ∈ A}
      = ∫ ω, (∫ l in Set.Icc a c, Set.indicator A (fun _ => (1 : ℝ)) (l, ω)) ∂P := by
  have h1 : ∀ l, P.real {ω | (l, ω) ∈ A}
      = ∫ ω, Set.indicator A (fun _ => (1 : ℝ)) (l, ω) ∂P := by
    intro l
    have hm : MeasurableSet {ω | (l, ω) ∈ A} := measurable_prodMk_left hA
    rw [← integral_indicator_one hm]
    rfl
  simp_rw [h1]
  refine integral_integral_swap ?_
  refine (integrable_indicator_iff hA).2 (integrableOn_const ?_ ?_)
  · exact measure_ne_top _ _
  · simp

lemma inner_eq {Ω : Type*} [MeasurableSpace Ω] (a c : ℝ) (A : Set (ℝ × Ω))
    (hA : MeasurableSet A) (ω : Ω) :
    ∫ l in Set.Icc a c, Set.indicator A (fun _ => (1 : ℝ)) (l, ω)
      = volume.real ({l | (l, ω) ∈ A} ∩ Set.Icc a c) := by
  have hm : MeasurableSet {l : ℝ | (l, ω) ∈ A} := measurable_prodMk_right hA
  rw [← measureReal_restrict_apply hm, ← integral_indicator_one hm]
  rfl

lemma inner_int {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a c : ℝ) (A : Set (ℝ × Ω)) (hA : MeasurableSet A) :
    Integrable (fun ω => ∫ l in Set.Icc a c, Set.indicator A (fun _ => (1 : ℝ)) (l, ω)) P := by
  refine Integrable.integral_prod_right (f := Set.indicator A (fun _ => (1 : ℝ))) ?_
  refine (integrable_indicator_iff hA).2 (integrableOn_const ?_ ?_)
  · exact measure_ne_top _ _
  · simp

end BilateralRegretLemma1Eq2

open BilateralRegret BilateralRegretLemma1Eq2 in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S B : Ω → ℝ) (hSm : Measurable S) (hBm : Measurable B)
    (hS : ∀ ω, S ω ∈ Set.Icc (0 : ℝ) 1) (hB : ∀ ω, B ω ∈ Set.Icc (0 : ℝ) 1)
    (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ω, GFT p (S ω) (B ω) ∂P =
      (∫ l in Set.Icc p 1, P.real {ω | S ω ≤ p ∧ p ≤ l ∧ l ≤ B ω})
        + ∫ l in Set.Icc 0 p, P.real {ω | S ω ≤ l ∧ l ≤ p ∧ p ≤ B ω} := by
  have hA1 : MeasurableSet {x : ℝ × Ω | S x.2 ≤ p ∧ p ≤ x.1 ∧ x.1 ≤ B x.2} := by
    measurability
  have hA2 : MeasurableSet {x : ℝ × Ω | S x.2 ≤ x.1 ∧ x.1 ≤ p ∧ p ≤ B x.2} := by
    measurability
  have e1 := swap_eq P p 1 _ hA1
  have e2 := swap_eq P 0 p _ hA2
  simp only [Set.mem_ofPred_eq] at e1 e2
  rw [e1, e2, ← integral_add (inner_int P _ _ _ hA1) (inner_int P _ _ _ hA2)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only
  rw [inner_eq _ _ _ hA1, inner_eq _ _ _ hA2]
  simp only [Set.mem_ofPred_eq, GFT, ind]
  have hb := hB ω
  have hs := hS ω
  by_cases h1 : S ω ≤ p <;> by_cases h2 : p ≤ B ω
  · have q1 : {l : ℝ | S ω ≤ p ∧ p ≤ l ∧ l ≤ B ω} ∩ Set.Icc p 1 = Set.Icc p (B ω) := by
      ext l; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨⟨_, h, h'⟩, _⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨h1, h, h'⟩, h, h'.trans hb.2⟩
    have q2 : {l : ℝ | S ω ≤ l ∧ l ≤ p ∧ p ≤ B ω} ∩ Set.Icc 0 p = Set.Icc (S ω) p := by
      ext l; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨⟨h, h', _⟩, _⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨h, h', h2⟩, hs.1.trans h, h'⟩
    rw [q1, q2, Real.volume_real_Icc, Real.volume_real_Icc, if_pos ⟨h1, h2⟩,
      max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  all_goals
    have hn : ¬(S ω ≤ p ∧ p ≤ B ω) := by tauto
    have q1 : {l : ℝ | S ω ≤ p ∧ p ≤ l ∧ l ≤ B ω} ∩ Set.Icc p 1 = ∅ := by
      ext l; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨⟨h, h', h''⟩, _⟩; exact hn ⟨h, h'.trans h''⟩
    have q2 : {l : ℝ | S ω ≤ l ∧ l ≤ p ∧ p ≤ B ω} ∩ Set.Icc 0 p = ∅ := by
      ext l; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨⟨h, h', h''⟩, _⟩; exact hn ⟨h.trans h', h''⟩
    rw [q1, q2, if_neg hn]
    simp
