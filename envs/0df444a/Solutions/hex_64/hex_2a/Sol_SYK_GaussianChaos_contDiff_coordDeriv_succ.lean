-- Prove2me | solution 1 for SYK.GaussianChaos.contDiff_coordDeriv_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:57:55.5679+00:00
-- url     : https://prove2.me/submissions/ad3ed8f4-76e1-44b6-ade9-184004c4940a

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
theorem _root_.solution (i : ι) (n : ℕ)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (coordDeriv i f) := by
  have hfd : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hconst : ContDiff ℝ n
      (fun _ : ι → ℝ => (Pi.single i (1 : ℝ) : ι → ℝ)) := by
    fun_prop
  have h := hfd.clm_apply hconst
  simpa only [← coordDeriv_eq_fderiv i (hf.of_le (by norm_num))] using h
end SYK.GaussianChaos
