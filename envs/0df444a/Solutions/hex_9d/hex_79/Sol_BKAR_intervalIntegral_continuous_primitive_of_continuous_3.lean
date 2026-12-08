-- Prove2me | solution 3 for BKAR.intervalIntegral_continuous_primitive_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:57:32.765129+00:00
-- url     : https://prove2.me/submissions/356c39cd-4e73-4c5f-92e1-e92bde712aa6

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_e1.hex_e9.Def_BKAR_PartialDeriv
import Definitions.hex_82.hex_9e.Def_BKAR_Smoothness
set_option autoImplicit false
open scoped ContDiff
open BKAR
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem solution
    {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    Continuous (fun b : ℝ => ∫ t in a..b, f t) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
