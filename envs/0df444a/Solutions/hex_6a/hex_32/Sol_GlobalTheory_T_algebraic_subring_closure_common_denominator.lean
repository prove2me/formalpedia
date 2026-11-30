-- Prove2me | solution 1 for GlobalTheory.T.algebraic_subring_closure_common_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:23:04.611178+00:00
-- url     : https://prove2.me/submissions/c2961662-6bcf-4694-a051-f424313bdb00

import Mathlib
import Definitions.hex_ea.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicSubringClosureCommonDenominator
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_17.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicSubringClosureCommonDenominatorStatement
import Theorems.hex_33.hex_54.Thm_GlobalTheory_finite_subring_common_denominator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [Algebra.IsAlgebraic ℚ Ω] (S : Finset Ω), ∃ D : ℕ, 0 < D ∧ ∀ x ∈ Subring.closure (S : Set Ω), ∃ k : ℕ, IsIntegral ℤ ((D : Ω) ^ k * x) := by
  first | exact @GlobalTheory.finite_subring_common_denominator | exact GlobalTheory.finite_subring_common_denominator | (intros; apply GlobalTheory.finite_subring_common_denominator <;> assumption)
end _root_.GlobalTheory.T
