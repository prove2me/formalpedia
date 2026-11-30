-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.pairing_list_reverse_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:34:30.062254+00:00
-- url     : https://prove2.me/submissions/2e02740b-d670-4e6c-8317-4ef35b71d324

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
variable {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution (S : HidaSetting k V P R) (B : LinearMap.BilinForm k V) (h : Contra S B) :
    ∀ (L : List (R × P)) (x y : V), B ((L.map S.f).prod x) y = B x ((L.reverse.map S.e).prod y)
  | [], x, y => by simp
  | v :: L, x, y => by
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, List.reverse_cons, List.map_append, List.prod_append,
      Module.End.mul_apply]
    have h1 : B (S.f v ((L.map S.f).prod x)) y = B ((L.map S.f).prod x) (S.e v y) := h _ _ _ _
    rw [h1, solution S B h L]
    simp
end Formalism.CohomologicalDescent.BinaryFormsExample
