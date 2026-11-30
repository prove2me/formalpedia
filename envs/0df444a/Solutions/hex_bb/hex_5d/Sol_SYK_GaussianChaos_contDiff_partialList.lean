-- Prove2me | solution 1 for SYK.GaussianChaos.contDiff_partialList
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:03:44.27226+00:00
-- url     : https://prove2.me/submissions/51f03ac9-dc4b-4470-9cfd-3738b7a06325

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_64.hex_2a.Thm_SYK_GaussianChaos_contDiff_coordDeriv_succ

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (l : List ι) (n : ℕ)
    {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ (l.length + n) f) :
    ContDiff ℝ n (partialList l f) := by
  induction l generalizing f with
  | nil => simpa [partialList] using hf
  | cons i l ih =>
      have hf' : ContDiff ℝ (l.length + n + 1) f := by
        convert hf using 1
        simp [List.length_cons, add_assoc, add_comm]
      have hd : ContDiff ℝ (l.length + n) (coordDeriv i f) :=
        contDiff_coordDeriv_succ i (l.length + n) hf'
      simpa [partialList] using ih hd
end SYK.GaussianChaos
