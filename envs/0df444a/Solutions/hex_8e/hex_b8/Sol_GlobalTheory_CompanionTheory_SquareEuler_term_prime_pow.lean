-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SquareEuler.term_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:31:37.720409+00:00
-- url     : https://prove2.me/submissions/12a07de6-18d4-46c2-830b-c4f0ccaf5bdd

import Mathlib
import Definitions.hex_02.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasProdMoebiusConvOfNormLe
import Theorems.hex_d4.hex_90.Thm_GlobalTheory_CompanionTheory_SquareEuler_natCast_pow_cpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped LSeries.notation ArithmeticFunction.Moebius
open LSeries
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareEuler
variable {M : ℕ} (c : DirichletCharacter ℂ M) {N : ℕ → ℂ} {s : ℂ}
namespace GlobalTheory.CompanionTheory.SquareEuler
theorem _root_.solution {p : ℕ} (hp : p.Prime) (e : ℕ) :
    LSeries.term (↗c * N) s (p ^ e) = N (p ^ e) * (c p * (p : ℂ) ^ (-s)) ^ e := by
  have hne : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  rw [LSeries.term_of_ne_zero hne, natCast_pow_cpow, Complex.cpow_neg]
  simp only [Pi.mul_apply, Nat.cast_pow, map_pow, mul_pow, inv_pow]
  rw [div_eq_mul_inv]
  ring
end GlobalTheory.CompanionTheory.SquareEuler
