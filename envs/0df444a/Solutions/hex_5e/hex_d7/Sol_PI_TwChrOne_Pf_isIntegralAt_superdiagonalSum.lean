-- Prove2me | solution 1 for PI.TwChrOne.Pf.isIntegralAt_superdiagonalSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:27:53.478131+00:00
-- url     : https://prove2.me/submissions/c98ddfb4-da36-44b5-a6fa-8eb64632e700

import Definitions.hex_12.hex_d7.Def_Formalism_PeriodIntegrals_TwChrOne
import Definitions.hex_c2.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedCharacterOne_IsIntegralAtSuperdiagonalSum
import Theorems.hex_89.hex_c9.Thm_PI_TwChrOne_Pf_mem_intS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open PI PI.TwChrOne PI.TwChrOne.Pf
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
variable {n : ℕ}
variable {kj N c : ℕ}
namespace PI.TwChrOne.Pf
theorem _root_.solution {r : Sp E (N + c) ≃ₗ[E] Sp E (N + c)} (hrI : ∀ (j : ℕ) i, IntAt P (r (Loc.eN E (N + c) j) i)) :
    IntAt P (Loc.n1Arg r) := by
  rw [← mem_intS]
  unfold Loc.n1Arg
  refine (intS P).sum_mem fun i _ => ?_
  unfold Loc.atN
  split_ifs
  · exact (mem_intS P).2 (hrI _ _)
  · exact (intS P).zero_mem
end PI.TwChrOne.Pf
