-- Prove2me | solution 1 for SYK.CLT.limitVariance_eq_scaledCoefficient_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:36:42.322134+00:00
-- url     : https://prove2.me/submissions/3ad07303-4c13-413b-9093-2100253923fa

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_5b.hex_1d.Def_SYK_CLT_Limit_RelativeCLT
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution
    (q : ℕ) (ℓ : ℝ → ℝ) (β : ℝ) :
    (limitVariance q ℓ β : ℝ) =
      (β * deriv ℓ β * Real.sqrt ((q.factorial : ℝ) / 2)) ^ 2 := by
  change (q.factorial : ℝ) / 2 * β ^ 2 * (deriv ℓ β) ^ 2 = _
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring
end SYK.CLT
