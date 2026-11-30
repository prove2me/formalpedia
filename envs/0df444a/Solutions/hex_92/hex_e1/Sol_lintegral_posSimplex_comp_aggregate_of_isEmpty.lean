-- Prove2me | solution 1 for lintegral_posSimplex_comp_aggregate_of_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:42.224756+00:00
-- url     : https://prove2.me/submissions/56110c3b-993b-4090-ad63-caf7e958015f

module
public import Definitions.hex_e2.hex_26.Def_StdSimplexMeasure_PositiveSimplex_SumIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_16.hex_81.Def_StdSimplexMeasure_PositiveSimplex_Aggregation

set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section
theorem _root_.solution
    {α β : Type*} [Fintype α] [Fintype β] [IsEmpty β]
    (f : α → β) (_hf : Function.Surjective f) (r : ℝ) (hr : 0 ≤ r)
    (g : (β → ℝ) → ENNReal) (_hg : Measurable g) :
    ∫⁻ x in posSimplex α r, g (FunOnFinite.linearMap ℝ ℝ f x) =
      ∫⁻ z in posSimplex β r, g z * posSimplexAggregateDensity f z := by
  let _ : IsEmpty α := ⟨fun a => isEmptyElim (f a)⟩
  have hα : posSimplex α r = Set.univ := by
    ext x
    simp [posSimplex, hr]
  have hβ : posSimplex β r = Set.univ := by
    ext z
    simp [posSimplex, hr]
  rw [hα, hβ, Measure.restrict_univ, Measure.volume_pi_eq_dirac,
    Measure.volume_pi_eq_dirac, lintegral_dirac]
  simp [Measure.restrict_univ, posSimplexAggregateDensity]
  congr 1
  funext b
  exact isEmptyElim b
