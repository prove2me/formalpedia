-- Prove2me | solution 1 for GlobalTheory.T.algebraNorm_eq_homogeneous_polynomial_in_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:57:37.176463+00:00
-- url     : https://prove2.me/submissions/274e861c-61fd-4214-87d8-8812cf9212a0

import Mathlib
import Definitions.hex_f8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraNormEqHomogeneousPolynomialInCoordinates
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_d5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraNormEqHomogeneousPolynomialInCoordinatesStatement
import Theorems.hex_f0.hex_b1.Thm_GlobalTheory_norm_isHomogeneous_poly_coords


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L],
  ∃ f : MvPolynomial (Fin (Module.finrank K L)) K, f.IsHomogeneous (Module.finrank K L) ∧
    ∀ x : L, Algebra.norm K x = MvPolynomial.eval (fun i => (Module.finBasis K L).repr x i) f := by
  first | exact @GlobalTheory.norm_isHomogeneous_poly_coords | exact GlobalTheory.norm_isHomogeneous_poly_coords | (intros; apply GlobalTheory.norm_isHomogeneous_poly_coords <;> assumption)
end _root_.GlobalTheory.T
