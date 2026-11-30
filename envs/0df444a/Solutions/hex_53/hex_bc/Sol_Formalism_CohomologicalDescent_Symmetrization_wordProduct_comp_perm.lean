-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.wordProduct_comp_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:51.329132+00:00
-- url     : https://prove2.me/submissions/c7dacc5f-bdba-44e2-95fc-4305242f130d

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_64.hex_49.Thm_Formalism_CohomologicalDescent_Symmetrization_content_comp_perm
import Theorems.hex_63.hex_c9.Thm_Formalism_CohomologicalDescent_Symmetrization_word_products_of_content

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
theorem _root_.solution {n : ℕ} (g : Fin n → R × P) (σ : Equiv.Perm (Fin n)) : S.Fw (g ∘ σ) = S.Fw g := by
  rw [← (word_products_of_content S g).1, ← (word_products_of_content S (g ∘ σ)).1, content_comp_perm]
end Formalism.CohomologicalDescent.Symmetrization
