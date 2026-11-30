-- Prove2me | solution 1 for GlobalTheory.iterate_pderiv_monomial_descFactorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:17.831406+00:00
-- url     : https://prove2.me/submissions/8f905af8-1661-474b-af8f-15e45653c8fc

import Mathlib
import Definitions.hex_93.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeHomogeneousBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {σ : Type*} (i : σ) (n : ℕ) (m : σ →₀ ℕ) (c : ℝ) :
    (pderiv i)^[n] (monomial m c) =
      monomial (m - Finsupp.single i n) (c * ((m i).descFactorial n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_monomial, Nat.descFactorial_succ, tsub_tsub,
      ← Finsupp.single_add]
    congr 1
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
    push_cast
    ring
end GlobalTheory
