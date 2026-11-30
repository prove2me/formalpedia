-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.casimir_on_tensor_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:36:29.175546+00:00
-- url     : https://prove2.me/submissions/93adfe12-9083-444b-b323-3172ca1c7ffe

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_1e.hex_57.Thm_Formalism_CohomologicalDescent_Symmetrization_unitSecond_apply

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
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : CasimirY := by
  intro k R P M _ _ _ _ _ _ n j
  refine LinearMap.ext fun z => ?_
  funext g
  simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, unitSecond_apply, Function.update_self,
    Function.update_idem, if_true, LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Prod.mk.eta, Function.update_eq_self, Finset.sum_const,
    Finset.card_univ]
end Formalism.CohomologicalDescent.Symmetrization
