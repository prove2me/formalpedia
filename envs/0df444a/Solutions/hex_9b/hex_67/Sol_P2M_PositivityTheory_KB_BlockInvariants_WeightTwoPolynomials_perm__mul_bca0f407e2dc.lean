-- Prove2me | solution 1 for P2M_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_perm__mul_bca0f407e2dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:10:55.432604+00:00
-- url     : https://prove2.me/submissions/d2ffebdd-ec91-427a-a096-6076b200a36b

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan
import Theorems.hex_d8.hex_94.Thm_P2M_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_perm__apply_3ec9fef5ec4d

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
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}
namespace PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
theorem _root_.solution (Z : Matrix (Fin q → Ix W m) (Fin q → Ix W m) ℂ) (σ : Equiv.Perm (Fin q))
    (w : Fin q → W) (A B : Fin q → Ix W m) :
    (perm' σ w * Z : Matrix (Fin q → Ix W m) (Fin q → Ix W m) ℂ) A B =
      if (∀ i, (A i).1 = w i) then Z (A ∘ σ) B else 0 := by
  rw [mul_apply, Finset.sum_eq_single (A ∘ σ)]
  · rw [perm'_apply]
    split_ifs with h1 h2 h2
    · rw [one_mul]
    · exact absurd h1.1 h2
    · exact absurd ⟨h2, rfl⟩ h1
    · rw [zero_mul]
  · intro K _ hK
    rw [perm'_apply, if_neg, zero_mul]
    rintro ⟨-, rfl⟩
    exact hK rfl
  · simp
end PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
