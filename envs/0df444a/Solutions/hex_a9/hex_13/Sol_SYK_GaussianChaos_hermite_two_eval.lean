-- Prove2me | solution 1 for SYK.GaussianChaos.hermite_two_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:01:21.279184+00:00
-- url     : https://prove2.me/submissions/5d551e32-eb0e-4c7c-8997-3e707d835cc5

module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite 2) = x ^ 2 - 1 := by
  rw [show 2 = 1 + 1 by decide, Polynomial.hermite_succ, Polynomial.hermite_one]
  simp
  ring
end SYK.GaussianChaos
