-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SquareEuler.LSeries_twist_moebius_conv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:24:39.764822+00:00
-- url     : https://prove2.me/submissions/32b2762a-5ded-4995-9128-3ce6ab2bd66e

import Mathlib
import Definitions.hex_02.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasProdMoebiusConvOfNormLe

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
theorem _root_.solution (hs : 1 < s.re) (hsum : LSeriesSummable N s) :
    L (↗c * ((↗μ : ℕ → ℂ) ⍟ N)) s = (L ↗c s)⁻¹ * L (↗c * N) s := by
  have hμ : LSeriesSummable (↗c * (↗μ : ℕ → ℂ)) s :=
    DirichletCharacter.LSeriesSummable_mul c (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hT : LSeriesSummable (↗c * N) s := DirichletCharacter.LSeriesSummable_mul c hsum
  rw [← DirichletCharacter.mul_convolution_distrib, LSeries_convolution' hμ hT]
  have h1 := DirichletCharacter.LSeries.mul_mu_eq_one c hs
  rw [eq_inv_of_mul_eq_one_right h1]
end GlobalTheory.CompanionTheory.SquareEuler
