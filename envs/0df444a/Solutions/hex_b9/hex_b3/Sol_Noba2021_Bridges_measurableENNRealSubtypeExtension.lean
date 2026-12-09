-- Prove2me | solution 1 for Noba2021.Bridges.measurableENNRealSubtypeExtension
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:27:54.065975+00:00
-- url     : https://prove2.me/submissions/50452e0b-ef6f-42ad-8c92-611cc77fa9f4

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {α : Type*} [MeasurableSpace α] (S : Set α)
    (f : S → ℝ≥0∞) (hf : Measurable f) :
    ∃ F : α → ℝ≥0∞, Measurable F ∧ ∀ x : S, F x = f x := by
  classical
  let c (q : ℚ) : ℝ≥0∞ := (Real.toNNReal (q:ℝ):ℝ≥0∞)
  have he (q : ℚ) : ∃ U : Set α, MeasurableSet U ∧
      (fun x : S => (x:α)) ⁻¹' U = f ⁻¹' Ioi (c q) := hf measurableSet_Ioi
  choose U hU hEq using he
  let V (q : ℚ) (x : α) : ℝ≥0∞ := (U q).indicator (fun _ => c q) x
  let F (x : α) := ⨆ q : ℚ, V q x
  refine ⟨F,Measurable.iSup (fun q => measurable_const.indicator (hU q)),?_⟩
  intro x
  have H (q : ℚ) : (x:α) ∈ U q ↔ c q < f x := by
    change x ∈ (fun x : S => (x:α)) ⁻¹' U q ↔ x ∈ f ⁻¹' Ioi (c q)
    rw [hEq q]
  change (⨆ q, V q x) = f x
  apply le_antisymm
  · apply iSup_le
    intro q
    by_cases h : (x:α) ∈ U q
    · simpa only [V,indicator_of_mem h] using ((H q).mp h).le
    · simpa only [V,indicator_of_notMem h] using (show 0 ≤ f x from zero_le)
  · by_contra! h
    obtain ⟨q,_,h₁,h₂⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
    change (⨆ z, V z x) < c q at h₁
    have H' := le_iSup (fun q => V q x) q
    exact (not_lt_of_ge (by simpa only [V,indicator_of_mem ((H q).mpr h₂)] using H')) h₁
