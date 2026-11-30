-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.nu_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:06:28.823017+00:00
-- url     : https://prove2.me/submissions/91179ab1-bb9d-486e-8323-e90efe55c835

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}
namespace PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
theorem _root_.solution (f : Fin q → Fin q) :
    (∑ j, Finsupp.single (f j) 1 : Fin q →₀ ℕ) = ∑ j, Finsupp.single j 1 ↔ Function.Bijective f := by
  constructor
  · intro h
    have hs : Function.Surjective f := by
      intro k
      by_contra hk
      push_neg at hk
      have := congrArg (fun g : Fin q →₀ ℕ => g k) h
      simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply] at this
      simp [hk] at this
    exact ⟨Finite.injective_iff_surjective.2 hs, hs⟩
  · intro h
    exact Fintype.sum_bijective f h _ _ fun _ => rfl
end PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
