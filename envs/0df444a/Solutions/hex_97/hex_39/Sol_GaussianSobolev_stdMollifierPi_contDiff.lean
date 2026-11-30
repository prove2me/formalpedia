-- Prove2me | solution 1 for GaussianSobolev.stdMollifierPi_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:34:43.151516+00:00
-- url     : https://prove2.me/submissions/d2d1827a-c216-4be6-9aea-45f9e5697f56

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Theorems.hex_0a.hex_ff.Thm_GaussianSobolev_stdMollifierEps_contDiff

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (stdMollifierPi n ε) := by
  unfold stdMollifierPi
  -- The function can be written as f x = ∏ i, (g i) x where g i = stdMollifierEps ε ∘ coord i
  have h_eq : (fun x : E n => ∏ i, stdMollifierEps ε (x i)) =
      ∏ i : Fin n, (fun x : E n => stdMollifierEps ε (x i)) := by
    ext x
    simp only [Finset.prod_apply]
  rw [h_eq]
  apply contDiff_infty.2
  intro m
  apply contDiff_prod' (t := Finset.univ)
  intro i _
  -- Each factor is stdMollifierEps ε ∘ (fun x => x i), composition of smooth functions
  exact ((contDiff_infty.1 (stdMollifierEps_contDiff hε) m)).comp
    ((contDiff_piLp_apply (n := ⊤) 2 (i := i)).of_le le_top)
end GaussianSobolev
