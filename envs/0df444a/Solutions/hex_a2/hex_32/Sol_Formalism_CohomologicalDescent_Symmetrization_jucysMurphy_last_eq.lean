-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.jucysMurphy_last_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:40:26.922493+00:00
-- url     : https://prove2.me/submissions/e01a776a-323c-4f15-86ff-6c1ed62e236c

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
  [Fintype P] [Fintype R] (S : HidaSetting k V P R)
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (n : ℕ) (z : Tens R P S.W (n + 1)) :
    xJM k S.EW (Fin.last n) z = Om k S.EW (Fin.last n) z +
      ∑ t : Fin n, permY k (Equiv.swap t.castSucc (Fin.last n)) z := by
  unfold xJM
  rw [LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.castSucc_lt_last]
end Formalism.CohomologicalDescent.Symmetrization
