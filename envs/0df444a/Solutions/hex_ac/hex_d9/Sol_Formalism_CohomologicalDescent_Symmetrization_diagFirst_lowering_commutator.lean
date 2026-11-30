-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.diagFirst_lowering_commutator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:34:31.54758+00:00
-- url     : https://prove2.me/submissions/6de19854-614f-45f7-ac70-d079646c2673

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
theorem _root_.solution (α β : P) (v : R × P) (x : V) : S.E (Sum.inl α) (Sum.inl β) (S.f v x) =
    S.f v (S.E (Sum.inl α) (Sum.inl β) x) - (if v.2 = α then S.f (v.1, β) x else 0) := by
  have h := S.comm (Sum.inl α) (Sum.inl β) (Sum.inr v.1) (Sum.inl v.2)
  simp only [Sum.inl.injEq, reduceCtorEq, if_false, zero_sub] at h
  have h2 := congrArg (fun T : Module.End k V => T x) h
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at h2
  have h3 : S.E (Sum.inl α) (Sum.inl β) (S.f v x) = S.f v (S.E (Sum.inl α) (Sum.inl β) x) +
    (S.E (Sum.inl α) (Sum.inl β) (S.f v x) - S.f v (S.E (Sum.inl α) (Sum.inl β) x)) := by abel
  have h4 : S.E (Sum.inl α) (Sum.inl β) (S.f v x) - S.f v (S.E (Sum.inl α) (Sum.inl β) x) =
      -(if v.2 = α then S.f (v.1, β) x else 0) := by
    unfold HidaSetting.f
    rw [h2]
    split_ifs <;> simp
  rw [h3, h4, sub_eq_add_neg]
end Formalism.CohomologicalDescent.Symmetrization
