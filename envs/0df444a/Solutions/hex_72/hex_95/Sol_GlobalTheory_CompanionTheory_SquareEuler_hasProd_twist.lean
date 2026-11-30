-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SquareEuler.hasProd_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:41:39.016744+00:00
-- url     : https://prove2.me/submissions/9ae14fc5-3a24-48cd-b65d-61046746fb33

import Mathlib
import Definitions.hex_02.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasProdMoebiusConvOfNormLe
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_CompanionTheory_SquareEuler_term_prime_pow
import Theorems.hex_e8.hex_e5.Thm_GlobalTheory_CompanionTheory_SquareEuler_term_mul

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
theorem _root_.solution (hN1 : N 1 = 1)
    (hNmul : ∀ {m n : ℕ}, m.Coprime n → N (m * n) = N m * N n)
    (hsum : LSeriesSummable N s) :
    HasProd (fun p : Nat.Primes => ∑' j : ℕ, N ((p : ℕ) ^ j) * (c p * ((p : ℕ) : ℂ) ^ (-s)) ^ j)
      (L (↗c * N) s) := by
  have hT : LSeriesSummable (↗c * N) s := DirichletCharacter.LSeriesSummable_mul c hsum
  have := EulerProduct.eulerProduct_hasProd (f := LSeries.term (↗c * N) s) ?_ ?_ hT.norm ?_
  · have h2 : L (↗c * N) s = ∑' n, LSeries.term (↗c * N) s n := rfl
    rw [h2]
    convert this using 2 with p
    exact tsum_congr fun j => (term_prime_pow c p.prop j).symm
  · simp [LSeries.term_of_ne_zero, hN1]
  · intro m n hmn
    exact term_mul c hNmul hmn
  · simp
end GlobalTheory.CompanionTheory.SquareEuler
