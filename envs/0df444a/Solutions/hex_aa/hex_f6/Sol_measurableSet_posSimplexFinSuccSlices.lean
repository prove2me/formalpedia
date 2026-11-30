-- Prove2me | solution 1 for measurableSet_posSimplexFinSuccSlices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:36.810911+00:00
-- url     : https://prove2.me/submissions/fcf7815b-4ed0-4979-8f49-dea46abdea96

module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic

set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section
theorem _root_.solution (n : ℕ) (r : ℝ) :
    MeasurableSet (posSimplexFinSuccSlices n r) := by
  have hsum : Measurable (fun p : ℝ × (Fin n → ℝ) => ∑ i, p.2 i) := by fun_prop
  change MeasurableSet ({p : ℝ × (Fin n → ℝ) | 0 ≤ p.1} ∩
    ({p | ∀ i, 0 ≤ p.2 i} ∩ {p | p.1 + ∑ i, p.2 i ≤ r}))
  have h := (measurableSet_le
    (measurable_const : Measurable fun _ : ℝ × (Fin n → ℝ) => (0 : ℝ))
    measurable_fst).inter
    ((MeasurableSet.iInter fun i => measurableSet_le
      (measurable_const : Measurable fun _ : ℝ × (Fin n → ℝ) => (0 : ℝ))
      ((measurable_pi_apply i).comp (measurable_snd : Measurable Prod.snd))).inter
      (measurableSet_le (measurable_fst.add hsum)
        (measurable_const : Measurable fun _ : ℝ × (Fin n → ℝ) => r)))
  convert h using 1
  ext p
  simp
