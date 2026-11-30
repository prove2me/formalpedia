-- Prove2me | solution 1 for GlobalTheory.T.monic_polynomial_primitive_over_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:11:17.651828+00:00
-- url     : https://prove2.me/submissions/447135f7-c43f-4d24-bccd-367794db9b3f

import Mathlib
import Definitions.hex_82.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicPolynomialPrimitiveOverBasis
import Mathlib
import Definitions.hex_fa.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicPolynomialPrimitiveOverBasisStatement
import Theorems.hex_88.hex_87.Thm_GlobalTheory_exists_monic_integral_primitive_multiple


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k C : Type) [Field k] [Field C] [Algebra k C] (d : ℕ) (t : Fin d → C) (α : C), AlgebraicIndependent k t → IsAlgebraic (IntermediateField.adjoin k (Set.range t)) α → ∃ (θ : C) (P : Polynomial (MvPolynomial (Fin d) k)), P.Monic ∧ Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ P = 0 ∧ IsAlgebraic (IntermediateField.adjoin k (Set.range t)) θ ∧ α ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range t)) {θ} ∧ ∀ R : Polynomial (MvPolynomial (Fin d) k), Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ R = 0 → P ∣ R := by
  first | exact @GlobalTheory.exists_monic_integral_primitive_multiple | exact GlobalTheory.exists_monic_integral_primitive_multiple | (intros; apply GlobalTheory.exists_monic_integral_primitive_multiple <;> assumption)
end _root_.GlobalTheory.T
