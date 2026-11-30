-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.raising_operators_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:37:13.467174+00:00
-- url     : https://prove2.me/submissions/e2c3846f-6e73-4585-a8e2-8049567d5a68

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
  (S : HidaSetting k V P R)
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (u v : R × P) : S.e u * S.e v = S.e v * S.e u := by
  have h := S.comm (Sum.inl u.2) (Sum.inr u.1) (Sum.inl v.2) (Sum.inr v.1)
  simp only [reduceCtorEq, if_false, sub_zero] at h
  exact sub_eq_zero.mp h
end Formalism.CohomologicalDescent.Symmetrization
