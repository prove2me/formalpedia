-- Prove2me | solution 1 for GlobalTheory.T.swap_polynomial_homogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:46:42.402484+00:00
-- url     : https://prove2.me/submissions/0092491a-51a9-4e53-8baf-04ff1e7093fa

import Mathlib
import Definitions.hex_2c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialHomogeneous
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_fd.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialHomogeneousStatement
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_b0.hex_e3.Thm_GlobalTheory_BlockPoint_SymPrim_exists_primitive_symm
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (x y : κ), x ≠ y → ∀ (φ ψ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ) (N : ℕ), (∀ (k d : ℕ) (M : MvPolynomial κ ℝ), M.IsHomogeneous d → 2 * k + d = N → φ ((MvPolynomial.X y - MvPolynomial.X x) ^ (2 * k) * mid x y M) = 1 / (2 * (2 * (k : ℝ) + 1)) * ψ ((MvPolynomial.X y - MvPolynomial.X x) ^ (2 * k + 1) * mid x y M)) → ∀ g : MvPolynomial κ ℝ, g.IsHomogeneous N → MvPolynomial.rename (Equiv.swap x y) g = g → ∃ J : MvPolynomial κ ℝ, J.IsHomogeneous (N + 1) ∧ MvPolynomial.pderiv y J - MvPolynomial.pderiv x J = g ∧ φ g = ψ J := by
  first | exact @GlobalTheory.BlockPoint.SymPrim.exists_primitive_symm | exact GlobalTheory.BlockPoint.SymPrim.exists_primitive_symm | (intros; apply GlobalTheory.BlockPoint.SymPrim.exists_primitive_symm <;> assumption)
end _root_.GlobalTheory.T
