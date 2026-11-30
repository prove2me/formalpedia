-- Prove2me | solution 1 for SYK.GaussianChaos.partialList_append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:18.793486+00:00
-- url     : https://prove2.me/submissions/93903661-b834-49bc-9c28-3a869454b590

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι]
namespace SYK.GaussianChaos
theorem _root_.solution (l₁ l₂ : List ι) (f : (ι → ℝ) → ℝ) :
    partialList (l₁ ++ l₂) f = partialList l₂ (partialList l₁ f) := by
  induction l₁ generalizing f with
  | nil => rfl
  | cons i l ih =>
      simpa [partialList] using ih (coordDeriv i f)
end SYK.GaussianChaos
