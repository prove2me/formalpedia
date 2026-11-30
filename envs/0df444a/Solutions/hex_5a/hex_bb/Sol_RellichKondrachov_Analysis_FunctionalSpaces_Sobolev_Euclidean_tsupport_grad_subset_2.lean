-- Prove2me | solution 2 for RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.tsupport_grad_subset
-- status  : ACCEPTED   (prove)
-- author  : @nonlocally
-- created : 2026-11-05T23:10:55.893203+00:00
-- url     : https://prove2.me/submissions/b7bb93eb-3ae3-48ea-af13-2671fcd7fbcc

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Topology.Algebra.Support
import Definitions.hex_11.hex_69.Def_RellichKondrachov_Analysis_FunctionalSpaces_Sobolev_Euclidean_H1
set_option autoImplicit true
open RellichKondrachov
open RellichKondrachov.Analysis
open RellichKondrachov.Analysis.FunctionalSpaces
open RellichKondrachov.Analysis.FunctionalSpaces.Sobolev
open RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean
open scoped ENNReal MeasureTheory
open MeasureTheory
variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
attribute [local instance] RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.instMeasurableSpaceH1
attribute [local instance] RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.instBorelSpaceH1
attribute [local instance] RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.instOpensMeasurableSpaceH1
variable (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

theorem solution (f : E → ℝ) : tsupport (grad (E := E) f) ⊆ tsupport f := by
  have hcomp :
      tsupport (grad (E := E) f) ⊆ tsupport (fderiv ℝ f) := by
    exact
      (tsupport_comp_subset
        (g := (InnerProductSpace.toDual ℝ E).symm) (hg := by simp)
        (f := fderiv ℝ f))
  exact hcomp.trans (tsupport_fderiv_subset (𝕜 := ℝ) (f := f))
