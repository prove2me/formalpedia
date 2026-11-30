-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.word_products_of_content
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:50:01.43505+00:00
-- url     : https://prove2.me/submissions/863e17da-78fa-4502-a0ae-7d022738b956

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_22.hex_fd.Thm_Formalism_CohomologicalDescent_Symmetrization_list_prod_map_eq_of_perm_pairwise_commute
import Theorems.hex_f9.hex_25.Thm_Formalism_CohomologicalDescent_Symmetrization_content_toList_perm_ofFn
import Theorems.hex_84.hex_f9.Thm_Formalism_CohomologicalDescent_Symmetrization_lowering_operators_commute_pair
import Theorems.hex_a4.hex_d8.Thm_Formalism_CohomologicalDescent_Symmetrization_raising_operators_commute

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
theorem _root_.solution {n : ℕ} (g : Fin n → R × P) : S.Fs (cont g) = S.Fw g ∧ S.Es (cont g) = S.Ew g := by
  constructor
  · unfold HidaSetting.Fs HidaSetting.Fw
    rw [list_prod_map_eq_of_perm_pairwise_commute S.f (fun a b => lowering_operators_commute_pair S a b) (content_toList_perm_ofFn g), List.map_ofFn]
    rfl
  · unfold HidaSetting.Es HidaSetting.Ew
    rw [list_prod_map_eq_of_perm_pairwise_commute S.e (fun a b => raising_operators_commute S a b) (content_toList_perm_ofFn g), List.map_ofFn]
    rfl
end Formalism.CohomologicalDescent.Symmetrization
