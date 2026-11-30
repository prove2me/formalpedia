-- Prove2me | solution 1 for lintegral_Icc_triangle_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:38.224261+00:00
-- url     : https://prove2.me/submissions/22a152fe-5795-490f-a47e-8de63985915c

module
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e2.hex_26.Def_StdSimplexMeasure_PositiveSimplex_SumIntegral

set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section
theorem _root_.solution (r : ℝ) (_hr : 0 ≤ r)
    (F : ℝ → ℝ → ENNReal) (hF : Measurable (Function.uncurry F)) :
    ∫⁻ t in Set.Icc (0 : ℝ) r, ∫⁻ s in Set.Icc t r, F t s =
      ∫⁻ s in Set.Icc (0 : ℝ) r, ∫⁻ t in Set.Icc (0 : ℝ) s, F t s := by
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc (0 : ℝ) r ∧ p.2 ∈ Set.Icc p.1 r}
  have hS : MeasurableSet S :=
    measurableSet_region_between_cc measurable_id measurable_const
      (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) r))
  have hG : Measurable (S.indicator fun p => F p.1 p.2) := hF.indicator hS
  have hcond (t s : ℝ) :
      t ∈ Set.Icc (0 : ℝ) r ∧ s ∈ Set.Icc t r ↔
        s ∈ Set.Icc (0 : ℝ) r ∧ t ∈ Set.Icc (0 : ℝ) s := by
    simp only [Set.mem_Icc]
    constructor
    · intro ⟨⟨ht0, _htr⟩, ⟨hts, hsr⟩⟩
      exact ⟨⟨le_trans ht0 hts, hsr⟩, ⟨ht0, hts⟩⟩
    · intro ⟨⟨_hs0, hsr⟩, ⟨ht0, hts⟩⟩
      exact ⟨⟨ht0, le_trans hts hsr⟩, ⟨hts, hsr⟩⟩
  have hleft :
      ∫⁻ t in Set.Icc (0 : ℝ) r, ∫⁻ s in Set.Icc t r, F t s =
        ∫⁻ t, ∫⁻ s, S.indicator (fun p => F p.1 p.2) (t, s) := by
    rw [← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) r
    · rw [Set.indicator_of_mem ht, ← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro s
      by_cases hs : s ∈ Set.Icc t r
      · simp [Set.indicator_of_mem hs, Set.indicator_of_mem (show (t, s) ∈ S from ⟨ht, hs⟩)]
      · simp [Set.indicator_of_notMem hs,
          Set.indicator_of_notMem (show (t, s) ∉ S from fun h => hs h.2)]
    · rw [Set.indicator_of_notMem ht]
      refine Eq.symm (lintegral_eq_zero_of_ae_eq_zero ?_)
      exact Filter.Eventually.of_forall fun s =>
        Set.indicator_of_notMem (fun h : (t, s) ∈ S => ht h.1)
          (fun p => F p.1 p.2)
  have hright :
      ∫⁻ s in Set.Icc (0 : ℝ) r, ∫⁻ t in Set.Icc (0 : ℝ) s, F t s =
        ∫⁻ s, ∫⁻ t, S.indicator (fun p => F p.1 p.2) (t, s) := by
    rw [← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro s
    by_cases hs : s ∈ Set.Icc (0 : ℝ) r
    · rw [Set.indicator_of_mem hs, ← lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ Set.Icc (0 : ℝ) s
      · have hmem : (t, s) ∈ S := (hcond t s).2 ⟨hs, ht⟩
        simp [Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
      · have hnmem : (t, s) ∉ S := fun h => ht ((hcond t s).1 h).2
        simp [Set.indicator_of_notMem ht, Set.indicator_of_notMem hnmem]
    · rw [Set.indicator_of_notMem hs]
      refine Eq.symm (lintegral_eq_zero_of_ae_eq_zero ?_)
      exact Filter.Eventually.of_forall fun t =>
        Set.indicator_of_notMem (fun h : (t, s) ∈ S => hs ((hcond t s).1 h).1)
          (fun p => F p.1 p.2)
  rw [hleft, hright]
  exact lintegral_lintegral_swap hG.aemeasurable
