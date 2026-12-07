-- Prove2me | solution 2 for BKAR.intervalIntegral_continuous_primitive_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:52:57.812139+00:00
-- url     : https://prove2.me/submissions/df640564-cb8f-4bb9-9995-2be28f5a620c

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
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
