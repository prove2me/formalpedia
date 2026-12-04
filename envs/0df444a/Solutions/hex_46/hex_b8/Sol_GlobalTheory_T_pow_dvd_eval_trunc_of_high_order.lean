-- Prove2me | solution 1 for GlobalTheory.T.pow_dvd_eval_trunc_of_high_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:37.370888+00:00
-- url     : https://prove2.me/submissions/467c719c-f12c-4f18-b5f6-bb5e82835ede

import Mathlib
import Definitions.hex_27.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdEvalTruncOfHighOrder
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdEvalTruncOfHighOrderStatement
import Theorems.hex_fd.hex_8e.Thm_P2M_GlobalTheory_trunc__eval_dvd_of_order_0eeb397a09d2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (B : Type) [CommRing B] (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → B), (∀ i, ∃ N : ℕ, (p : B) ∣ z i ^ N) → ∃ L : ℕ, ∀ (k : ℕ) (h : MvPowerSeries σ B), (∀ α : σ →₀ ℕ, α.degree < L * k → coeff α h = 0) → ∀ n : σ →₀ ℕ, (p : B) ^ k ∣ MvPolynomial.eval z (trunc' B n h) := by
  first | exact @GlobalTheory.trunc'_eval_dvd_of_order | exact GlobalTheory.trunc'_eval_dvd_of_order | (intros; apply GlobalTheory.trunc'_eval_dvd_of_order <;> assumption)
end _root_.GlobalTheory.T
