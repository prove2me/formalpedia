-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.content_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T05:57:29.736769+00:00
-- url     : https://prove2.me/submissions/d53297df-87f3-4663-b949-241eca6e03bd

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
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {ι : Type*} {n : ℕ}
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution : Function.Surjective (cont : (Fin n → ι) → Sym ι n) := by
  rintro ⟨m, hm⟩
  induction m using Quotient.inductionOn with
  | h l =>
    have hl : l.length = n := by simpa using hm
    subst hl
    refine ⟨l.get, Subtype.ext ?_⟩
    change Finset.univ.val.map l.get = _
    rw [Fin.univ_val_map, List.ofFn_get]
    rfl
end Formalism.CohomologicalDescent.Symmetrization
