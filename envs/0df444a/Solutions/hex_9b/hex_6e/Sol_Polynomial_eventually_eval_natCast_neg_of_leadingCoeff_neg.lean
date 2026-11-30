-- Prove2me | solution 1 for Polynomial.eventually_eval_natCast_neg_of_leadingCoeff_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:51:45.859104+00:00
-- url     : https://prove2.me/submissions/3a4986b2-183a-4be5-a284-bfa9cd32c364

import Mathlib
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics

set_option autoImplicit true
open Polynomial
open Filter
namespace Polynomial
theorem _root_.solution {p : ℚ[X]} (hp : p.leadingCoeff < 0) :
    ∀ᶠ t : ℕ in atTop, p.eval (t : ℚ) < 0 := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · refine Eventually.of_forall fun t ↦ ?_
    rw [eq_C_of_natDegree_eq_zero h0, eval_C]
    simpa [leadingCoeff, h0] using hp
  · have hdeg : 0 < p.degree := natDegree_pos_iff_degree_pos.mp hpos
    have := (p.tendsto_atBot_of_leadingCoeff_nonpos hdeg hp.le).comp
      (tendsto_natCast_atTop_atTop (R := ℚ))
    exact this.eventually_lt_atBot 0
end Polynomial
