-- Prove2me | solution 1 for GlobalTheory.T.exists_common_denominator_nilpotent_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:24:39.724034+00:00
-- url     : https://prove2.me/submissions/10afbfac-9541-4eb2-9080-dd6d79ca823d

import Mathlib
import Definitions.hex_1e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCommonDenominatorNilpotentCoboundary
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_18.hex_57.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCommonDenominatorNilpotentCoboundaryStatement
import Theorems.hex_70.hex_6a.Thm_GlobalTheory_exists_common_denominator_of_isNilpotent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B A : Type) [CommRing B] [CommRing A] [Algebra ℚ B] [Algebra B A] [Algebra.FiniteType B A] [IsReduced A] [Nontrivial B], Function.Injective (algebraMap B A) → ∀ s : Finset A, (∀ f ∈ s, IsNilpotent (f ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] f)) → ∃ b : B, b ≠ 0 ∧ ∀ f ∈ s, ∃ b' : B, algebraMap B A b * f = algebraMap B A b' := by
  first | exact @GlobalTheory.exists_common_denominator_of_isNilpotent | exact GlobalTheory.exists_common_denominator_of_isNilpotent | (intros; apply GlobalTheory.exists_common_denominator_of_isNilpotent <;> assumption)
end _root_.GlobalTheory.T
