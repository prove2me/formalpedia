-- Prove2me | solution 1 for GlobalTheory.T.primitive_element_coordinate_polynomials
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:03:12.089413+00:00
-- url     : https://prove2.me/submissions/b9e51a83-89bc-42e6-b186-85d70c8e2e1f

import Mathlib
import Definitions.hex_d0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementCoordinatePolynomials
import Mathlib
import Definitions.hex_08.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementCoordinatePolynomialsStatement
import Theorems.hex_b6.hex_11.Thm_GlobalTheory_commonDenominator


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
theorem _root_.solution : ∀ (k C : Type) [Field k] [Field C] [Algebra k C] (d m : ℕ) (t : Fin d → C) (θ : C) (x : Fin m → C), IsAlgebraic (IntermediateField.adjoin k (Set.range t)) θ → (∀ j, x j ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range t)) {θ}) → ∃ (Δ : MvPolynomial (Fin d) k) (Q : Fin m → Polynomial (MvPolynomial (Fin d) k)), MvPolynomial.aeval t Δ ≠ 0 ∧ ∀ j, Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom θ (Q j) = MvPolynomial.aeval t Δ * x j := by
  first | exact @GlobalTheory.commonDenominator | exact GlobalTheory.commonDenominator | (intros; apply GlobalTheory.commonDenominator <;> assumption)
end _root_.GlobalTheory.T
