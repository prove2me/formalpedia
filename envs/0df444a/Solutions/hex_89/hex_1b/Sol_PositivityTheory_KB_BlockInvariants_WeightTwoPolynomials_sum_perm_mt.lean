-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.sum_perm_mt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:06:29.849125+00:00
-- url     : https://prove2.me/submissions/8c139304-a03b-4608-bcab-d3153172e5e3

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
theorem _root_.solution (x : Fin q → Matrix ι ι ℂ) (I J : Fin q → ι)
    (hx : ∀ j, x j = Matrix.single (I j) (J j) 1) :
    ∑ σ : Equiv.Perm (Fin q), mt (fun j => x (σ j)) = symU I J := by
  refine Finset.sum_congr rfl fun σ _ => ?_
  ext K L
  simp only [mt, of_apply, hx, Matrix.single_apply]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  apply propext
  constructor
  · intro h
    exact ⟨funext fun i => (h i).1, funext fun i => (h i).2⟩
  · rintro ⟨h1, h2⟩ i
    exact ⟨congrFun h1 i, congrFun h2 i⟩
end PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
