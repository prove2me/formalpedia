-- Prove2me | solution 1 for GlobalTheory.T.residue_algebraic_polynomial_divisible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:45:46.942432+00:00
-- url     : https://prove2.me/submissions/3e943865-4321-48c3-a202-3c2ee2e61c12

import Mathlib
import Definitions.hex_df.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueAlgebraicPolynomialDivisible
import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_89.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueAlgebraicPolynomialDivisibleStatement
import Theorems.hex_6f.hex_81.Thm_GlobalTheory_K5_exists_int_poly_root_mod_p


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ωl : Type) [Field Ωl] [Algebra (O0 p) Ωl], IsClo p Ωl → ∀ (v : Valuation Ωl ℝ≥0), (∀ x : Ωl, v x ≤ 1 ↔ IsInt p x) → v (p : Ωl) < 1 → ∀ (y : Ωl) (b : O0 p), IsAlgebraic ℤ y → v y ≤ 1 → v (y - algebraMap (O0 p) Ωl b) < 1 → ∃ P : ℤ[X], P.map (Int.castRingHom (ZMod p)) ≠ 0 ∧ (p : O0 p) ∣ aeval b P := by
  first | exact @GlobalTheory.K5.exists_int_poly_root_mod_p | exact GlobalTheory.K5.exists_int_poly_root_mod_p | (intros; apply GlobalTheory.K5.exists_int_poly_root_mod_p <;> assumption)
end _root_.GlobalTheory.T
