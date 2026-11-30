-- Prove2me | solution 1 for GaussianSobolev.stdMollifierPi_integral_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:35:36.566549+00:00
-- url     : https://prove2.me/submissions/54a9feb1-b836-4bf1-a52b-ff9a38b188e6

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
import Theorems.hex_b3.hex_53.Thm_GaussianSobolev_stdMollifierEps_integral_eq_one

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) :
    ∫ x, stdMollifierPi n ε x = 1 := by
  -- By Fubini, the integral of a product equals the product of integrals
  unfold stdMollifierPi
  -- Volume on E n = PiLp 2 (fun _ => ℝ) equals pushforward of volume on Fin n → ℝ via toLp
  have hvol : (volume : Measure (E n)) = Measure.map (MeasurableEquiv.toLp 2 (Fin n → ℝ)) volume :=
    (PiLp.volume_preserving_toLp (Fin n)).map_eq.symm
  rw [hvol]
  rw [integral_map_equiv (MeasurableEquiv.toLp 2 (Fin n → ℝ))]
  -- Now the integrand is ∏ i, stdMollifierEps ε (toLp 2 x i) = ∏ i, stdMollifierEps ε (x i)
  simp only [MeasurableEquiv.coe_toLp]
  -- Use Fubini (volume version): ∫ ∏ᵢ fᵢ(xᵢ) = (∫ fᵢ)^n
  rw [integral_fintype_prod_volume_eq_pow]
  -- Each 1D integral is 1
  simp only [stdMollifierEps_integral_eq_one hε, one_pow]
end GaussianSobolev
