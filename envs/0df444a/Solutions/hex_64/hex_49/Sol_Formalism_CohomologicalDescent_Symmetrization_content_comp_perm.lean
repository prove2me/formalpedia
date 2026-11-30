-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.content_comp_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:36:57.011558+00:00
-- url     : https://prove2.me/submissions/bb6467ff-c286-42ef-b71d-3c6ed579fded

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
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {ι : Type*} {n : ℕ} (g : Fin n → ι) (σ : Equiv.Perm (Fin n)) :
    cont (g ∘ σ) = cont g := by
  apply Subtype.ext
  simp only [cont]
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
end Formalism.CohomologicalDescent.Symmetrization
