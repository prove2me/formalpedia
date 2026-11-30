-- Prove2me | solution 1 for GlobalTheory.T.finite_of_bounded_image_in_finitely_generated_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:33:02.780434+00:00
-- url     : https://prove2.me/submissions/dffde5bd-1a8e-4846-8e91-e1e7e58f2821

import Mathlib
import Definitions.hex_d0.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfBoundedImageInFinitelyGeneratedSubgroup
import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_89.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfBoundedImageInFinitelyGeneratedSubgroupStatement
import Theorems.hex_b0.hex_13.Thm_GlobalTheory_finite_of_bounded_image_closure_finset


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V E : Type} [AddCommGroup V] [Module ℚ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Φ : V →+ E), (∀ (k : ℕ) (e : Fin k → V), LinearIndependent ℚ e → LinearIndependent ℝ (fun j => Φ (e j))) → ∀ (S : Finset V) (Y : Set V), Y ⊆ (AddSubgroup.closure (S : Set V) : Set V) → ∀ R : ℝ, (∀ y ∈ Y, ‖Φ y‖ ≤ R) → Y.Finite := by
  first | (exact @GlobalTheory.finite_of_bounded_image_closure_finset) | (exact GlobalTheory.finite_of_bounded_image_closure_finset) | (intros; apply GlobalTheory.finite_of_bounded_image_closure_finset  <;> assumption)
end _root_.GlobalTheory.T
