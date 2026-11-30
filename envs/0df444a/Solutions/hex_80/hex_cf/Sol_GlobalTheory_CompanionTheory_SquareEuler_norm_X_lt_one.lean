-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SquareEuler.norm_X_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:20:46.205154+00:00
-- url     : https://prove2.me/submissions/2a7b27d7-2090-4d09-be4a-c6ba55fbac38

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
theorem _root_.solution (hs : 0 < s.re) {p : ℕ} (hp : p.Prime) :
    ‖c p * (p : ℂ) ^ (-s)‖ < 1 := by
  have h1 : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simpa using hs)
  calc ‖c p * (p : ℂ) ^ (-s)‖ = ‖c p‖ * ‖(p : ℂ) ^ (-s)‖ := norm_mul _ _
    _ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ := by gcongr; exact c.norm_le_one _
    _ < 1 := by simpa using h1
end GlobalTheory.CompanionTheory.SquareEuler
