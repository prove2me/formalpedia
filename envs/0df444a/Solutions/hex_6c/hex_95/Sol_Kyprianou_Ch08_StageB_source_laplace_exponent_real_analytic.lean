-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_laplace_exponent_real_analytic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:51:36.604711+00:00
-- url     : https://prove2.me/submissions/20b32851-a9b4-462e-aa35-50a618ae6493

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Probability.Moments.MGFAnalytic

set_option autoImplicit false
open Set Filter Topology ProbabilityTheory MeasureTheory Kyprianou.Ch08
open scoped NNReal ENNReal

/-- A positive argument lies inside the source moment domain; the source
    Laplace exponent is the time-one cumulant-generating function there. -/
theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ) :
    AnalyticOnNhd ℝ ψ (Ioi 0) := by
  have hI : Ioi (0 : ℝ) ⊆ integrableExpSet (D.X 1) P := by
    intro c hc
    exact (hψ c 1 (show 0 < c from hc).le zero_lt_one).1
  have hA : AnalyticOnNhd ℝ (cgf (D.X 1) P) (Ioi 0) :=
    analyticOnNhd_cgf.mono fun c hc =>
      mem_interior_iff_mem_nhds.mpr (mem_of_superset (Ioi_mem_nhds hc) hI)
  refine hA.congr isOpen_Ioi ?_
  intro c hc
  have h := (hψ c 1 (show 0 < c from hc).le zero_lt_one).2
  change ψ c = Real.log (∫ w, Real.exp (c*D.X 1 w) ∂P) / ((1 : ℝ≥0) : ℝ) at h
  simpa only [cgf,mgf,NNReal.coe_one,div_one] using h.symm
