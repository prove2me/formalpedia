-- Prove2me | solution 1 for SYK.GaussianChaos.multiIndexList_length
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:58:01.215928+00:00
-- url     : https://prove2.me/submissions/435ec4b2-f0e0-46d8-a853-3263888cc7ad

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
omit [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (α : ι → ℕ) :
    (multiIndexList α).length = ∑ i, α i := by
  classical
  simp [multiIndexList, List.length_flatMap]
end SYK.GaussianChaos
