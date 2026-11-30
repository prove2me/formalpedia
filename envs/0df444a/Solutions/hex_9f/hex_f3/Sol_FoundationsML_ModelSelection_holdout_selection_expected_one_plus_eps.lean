-- Prove2me | solution 1 for FoundationsML.ModelSelection.holdout_selection_expected_one_plus_eps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:30:02.271246+00:00
-- url     : https://prove2.me/submissions/02040f47-5373-4c7d-8c8b-6a01f8ecf5fb

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError
import Theorems.hex_28.hex_88.Thm_FoundationsML_ModelSelection_srm_prior_weighted_expected_one_plus_eps

open MeasureTheory

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} [MeasurableSpace X] (D : Measure X) [IsProbabilityMeasure D]
    (c : X → Y) (K : ℕ) (g : Fin K → X → Y) (hA : ∀ j, MeasurableSet {x | g j x ≠ c x})
    (m : ℕ) (hm : 0 < m) (sel : (Fin m → X) → Fin K) (hsel_meas : Measurable sel)
    (hsel : ∀ S j, EmpiricalError S c (g (sel S)) ≤ EmpiricalError S c (g j))
    (ε : ℝ) (hε : 0 < ε) (j : Fin K) :
    ∫ S, GeneralizationError D c (g (sel S)) ∂(Measure.pi (fun _ : Fin m => D)) ≤
      (1 + ε) * GeneralizationError D c (g j) + (1 + ε) ^ 2 * Real.log K / (2 * ε * m) := by
  have hK : 0 < K := Fin.pos j
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  set h : ℕ → X → Y := fun i => if hi : i < K then g ⟨i, hi⟩ else g ⟨0, hK⟩ with hh
  have hhA : ∀ i, MeasurableSet {x | h i x ≠ c x} := by
    intro i
    by_cases hi : i < K
    · simp only [hh, dif_pos hi]; exact hA _
    · simp only [hh, dif_neg hi]; exact hA _
  have hhv : ∀ a : Fin K, h a.val = g a := by
    intro a; simp only [hh, dif_pos a.2]
  set w : ℕ → ℝ := fun i => if i < K then 1 / (K : ℝ) else 0 with hw
  have hw0 : ∀ i, 0 ≤ w i := by intro i; simp only [hw]; split_ifs <;> positivity
  have hwz : ∀ i ∉ Finset.range K, w i = 0 := by
    intro i hi; simp only [Finset.mem_range] at hi; simp [hw, hi]
  have hws : Summable w := summable_of_ne_finset_zero hwz
  have hwsum : ∑' i, w i = 1 := by
    have hc : ∑ i ∈ Finset.range K, w i = ∑ _i ∈ Finset.range K, (1 / (K : ℝ)) :=
      Finset.sum_congr rfl (fun i hi => by
        simp only [Finset.mem_range] at hi; simp only [hw, if_pos hi])
    rw [tsum_eq_sum hwz, hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hwpos : ∀ i, 0 < w i → i < K := by
    intro i hi; by_contra hc; simp [hw, hc] at hi
  have hwval : ∀ a : Fin K, w a.val = 1 / (K : ℝ) := by intro a; simp [hw, a.2]
  set sel' : (Fin m → X) → ℕ := fun S => (sel S).val with hsel'
  have hsel'_meas : Measurable sel' := (measurable_of_countable (fun a : Fin K => a.val)).comp hsel_meas
  have hsel0 : ∀ S, 0 < w (sel' S) := by
    intro S; simp only [hsel', hwval]; positivity
  have hopt : ∀ S i, 0 < w i →
      EmpiricalError S c (h (sel' S)) + (1 + ε) * Real.log (1 / w (sel' S)) / (2 * ε * m) ≤
        EmpiricalError S c (h i) + (1 + ε) * Real.log (1 / w i) / (2 * ε * m) := by
    intro S i hi
    have hiK := hwpos i hi
    have e1 : w i = 1 / (K : ℝ) := hwval ⟨i, hiK⟩
    simp only [hsel', hwval, e1, hhv]
    have := hsel S ⟨i, hiK⟩
    have e2 : h i = g ⟨i, hiK⟩ := hhv ⟨i, hiK⟩
    rw [e2]
    linarith
  have key := srm_prior_weighted_expected_one_plus_eps D c h hhA w hw0 hws (le_of_eq hwsum) m hm
    ε hε sel' hsel'_meas hsel0 hopt j.val (by rw [hwval]; positivity)
  simp only [hsel', hhv, hwval, one_div_one_div] at key
  exact key
