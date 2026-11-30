-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.iota_weight_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:49:00.611489+00:00
-- url     : https://prove2.me/submissions/ecf1f047-d37a-476d-ba2a-57b4017bf038

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_c3.hex_a0.Thm_Formalism_CohomologicalDescent_Symmetrization_list_raising_mem_weightSpace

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : IotaWeight := by
  intro k V P R _ _ _ _ _ _ _ S n ν v m hv
  unfold HidaSetting.iota
  refine Submodule.smul_mem _ _ ?_
  have h := list_raising_mem_weightSpace S m.1.toList ν v hv
  rw [Multiset.coe_toList] at h
  exact h
end Formalism.CohomologicalDescent.Symmetrization
