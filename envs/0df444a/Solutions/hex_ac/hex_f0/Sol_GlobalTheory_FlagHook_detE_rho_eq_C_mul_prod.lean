-- Prove2me | solution 1 for GlobalTheory.FlagHook.detE_rho_eq_C_mul_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:44:42.271345+00:00
-- url     : https://prove2.me/submissions/b64d7e77-5b3f-4da9-9308-3973b38cf56e

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_99.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook
namespace GlobalTheory.FlagHook
theorem _root_.solution (N : ℕ) :
    ∃ c : ℝ, detE (rho N) =
      C c * ∏ p ∈ (univ : Finset (Fin N)).sigma (fun a => Ioi a), (X p.2 - X p.1) := by
  have h : (Matrix.of fun i c : Fin N =>
      (C ((((rho N) c).factorial : ℝ)⁻¹) * X i ^ (rho N) c : MvPolynomial (Fin N) ℝ)) =
      Matrix.of fun i c : Fin N => C ((((rho N) c).factorial : ℝ)⁻¹) *
        ((Matrix.vandermonde (X : Fin N → MvPolynomial (Fin N) ℝ)).submatrix id Fin.revPerm) i c := by
    ext i c : 2
    have : (rho N) c = ((Fin.rev c : Fin N) : ℕ) := by simp [rho, Fin.val_rev]; omega
    simp [Matrix.vandermonde_apply, this]
  refine ⟨(∏ c : Fin N, (((rho N) c).factorial : ℝ)⁻¹) *
    ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) : ℤ) : ℝ), ?_⟩
  rw [detE, h, Matrix.det_mul_row, Matrix.det_permute', Matrix.det_vandermonde, prod_sigma,
    map_mul, map_prod, map_intCast, mul_assoc]
end GlobalTheory.FlagHook
