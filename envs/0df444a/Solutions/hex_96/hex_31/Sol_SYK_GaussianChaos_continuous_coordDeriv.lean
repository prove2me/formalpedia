-- Prove2me | solution 1 for SYK.GaussianChaos.continuous_coordDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:01:34.739813+00:00
-- url     : https://prove2.me/submissions/b1ce8301-175c-4406-8fe2-dd80de0b2b35

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_7a.hex_34.Thm_SYK_GaussianChaos_coordDeriv_eq_fderiv

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (i : ι) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous (coordDeriv i f) := by
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have h : Continuous (fun g => (fderiv ℝ f g) (Pi.single i 1)) :=
    hfd.clm_apply continuous_const
  simpa only [← coordDeriv_eq_fderiv i hf] using h
end SYK.GaussianChaos
