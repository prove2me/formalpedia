-- Prove2me | solution 1 for P2M_sup__le_sum_abs_1884c8104cdb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:04.63679+00:00
-- url     : https://prove2.me/submissions/f6d5dedb-dee1-40b1-a047-ae67cf704ad0

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure

set_option autoImplicit false
open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]
theorem _root_.solution {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} :
    s.sup' hs f ≤ ∑ i ∈ s, |f i| := by
  apply Finset.sup'_le
  intro i hi
  exact le_trans (le_abs_self _) (Finset.single_le_sum (fun j _ => abs_nonneg (f j)) hi)
