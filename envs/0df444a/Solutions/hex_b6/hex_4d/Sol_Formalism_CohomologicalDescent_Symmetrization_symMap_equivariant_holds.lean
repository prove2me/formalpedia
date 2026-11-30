-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.symMap_equivariant_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:02:10.111017+00:00
-- url     : https://prove2.me/submissions/d498f240-f08c-4a31-bbc0-912671bb9aa3

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_58.hex_a6.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_perm_invariant
import Theorems.hex_bc.hex_c6.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_diagSecond_intertwines
import Theorems.hex_fb.hex_5c.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_diagFirst_intertwines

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
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : MuEquivariant := by
  intro k V P R _ _ _ _ _ _ _ S n z
  exact ⟨fun c d => symMap_diagSecond_intertwines S n c d z, fun α β => symMap_diagFirst_intertwines S n α β z,
    fun σ => symMap_perm_invariant S n σ z⟩
end Formalism.CohomologicalDescent.Symmetrization
