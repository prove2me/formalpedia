-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.pairing_list_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:50:18.499555+00:00
-- url     : https://prove2.me/submissions/dc1a6354-4879-4b57-8b5b-7811321ee3a4

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_69.hex_d0.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_pairing_list_reverse_adjoint
import Theorems.hex_22.hex_fd.Thm_Formalism_CohomologicalDescent_Symmetrization_list_prod_map_eq_of_perm_pairwise_commute
import Theorems.hex_a4.hex_d8.Thm_Formalism_CohomologicalDescent_Symmetrization_raising_operators_commute
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution (S : HidaSetting k V P R) (B : LinearMap.BilinForm k V) (h : Contra S B) (L : List (R × P)) (x y : V) :
    B ((L.map S.f).prod x) y = B x ((L.map S.e).prod y) := by
  rw [pairing_list_reverse_adjoint S B h, list_prod_map_eq_of_perm_pairwise_commute S.e (fun a b => raising_operators_commute S a b) (List.reverse_perm L)]
end Formalism.CohomologicalDescent.BinaryFormsExample
