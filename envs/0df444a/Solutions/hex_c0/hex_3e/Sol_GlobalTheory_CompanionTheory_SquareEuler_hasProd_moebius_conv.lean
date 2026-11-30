-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SquareEuler.hasProd_moebius_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:50:28.199464+00:00
-- url     : https://prove2.me/submissions/40bc0d03-aac2-4b93-bff3-2001c7187ac6

import Mathlib
import Definitions.hex_02.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasProdMoebiusConvOfNormLe
import Theorems.hex_80.hex_cf.Thm_GlobalTheory_CompanionTheory_SquareEuler_norm_X_lt_one
import Theorems.hex_72.hex_95.Thm_GlobalTheory_CompanionTheory_SquareEuler_hasProd_twist
import Theorems.hex_5b.hex_a0.Thm_GlobalTheory_CompanionTheory_SquareEuler_LSeries_twist_moebius_conv
import Theorems.hex_ea.hex_de.Thm_GlobalTheory_CompanionTheory_SquareEuler_local_factor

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
    (hs : 1 < s.re) (hsum : LSeriesSummable N s) :
    HasProd (fun p : Nat.Primes =>
        (∑' j : ℕ, N ((p : ℕ) ^ j) * (c p * ((p : ℕ) : ℂ) ^ (-s)) ^ j) /
          (1 + c p * ((p : ℕ) : ℂ) ^ (-s)))
      (L (↗c * ((↗μ : ℕ → ℂ) ⍟ N)) s * L ↗(c ^ 2) (2 * s)) := by
  have h2s : 1 < (2 * s).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  have hA := hasProd_twist c hN1 hNmul hsum
  have hB := DirichletCharacter.LSeries_eulerProduct_hasProd (c ^ 2) h2s
  have hC := DirichletCharacter.LSeries_eulerProduct_hasProd c hs
  have hCne : L ↗c s ≠ 0 := DirichletCharacter.LSeries_ne_zero_of_one_lt_re c hs
  have hCi := hC.inv₀ hCne
  have hP := (hA.mul hCi).mul hB
  rw [LSeries_twist_moebius_conv c hs hsum]
  convert hP using 1
  · funext p
    have hX := norm_X_lt_one c (s := s) (by linarith) p.prop
    rw [← local_factor hX, inv_inv]
    have hsq : (c ^ 2) ((p : ℕ) : ZMod M) * ((p : ℕ) : ℂ) ^ (-(2 * s)) =
        (c p * ((p : ℕ) : ℂ) ^ (-s)) ^ 2 := by
      have h3 : -(2 * s) = ((2 : ℕ) : ℂ) * (-s) := by push_cast; ring
      rw [h3, Complex.cpow_nat_mul, mul_pow]
      congr 1
      exact MulChar.pow_apply' c (by norm_num) _
    rw [hsq]
  · ring
end GlobalTheory.CompanionTheory.SquareEuler
