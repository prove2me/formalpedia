-- Prove2me | solution 1 for PI.GoodTwo.AlgebraicValuationTrichotomy.rat_int_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:44:58.687931+00:00
-- url     : https://prove2.me/submissions/735fe12e-437e-4378-a174-8c752d9197c1

import Mathlib
import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GoodTwo PI.GoodTwo.AlgebraicValuationTrichotomy
open NumberField QuadraticAlgebra
namespace PI.GoodTwo.AlgebraicValuationTrichotomy
theorem _root_.solution (q : ℚ) (h : IsIntegral ℤ q) : ∃ n : ℤ, q = n := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact ⟨n, by rw [← hn, eq_intCast]⟩
end PI.GoodTwo.AlgebraicValuationTrichotomy
