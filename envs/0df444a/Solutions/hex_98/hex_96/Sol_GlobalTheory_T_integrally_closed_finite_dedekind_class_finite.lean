-- Prove2me | solution 1 for GlobalTheory.T.integrally_closed_finite_dedekind_class_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:38:47.759591+00:00
-- url     : https://prove2.me/submissions/3d8b5d5a-d4f2-4e00-8fa0-857be41513e9

import Mathlib
import Definitions.hex_1c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedFiniteDedekindClassFinite
import Mathlib
import Definitions.hex_31.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedFiniteDedekindClassFiniteStatement
import Theorems.hex_d9.hex_ff.Thm_GlobalTheory_IntClosedOrder_isDedekindDomain_and_finite_classGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CharZero A] [Module.Finite ℤ A],
    IsDedekindDomain A ∧ Finite (ClassGroup A) := by
  first | exact @GlobalTheory.IntClosedOrder.isDedekindDomain_and_finite_classGroup | exact GlobalTheory.IntClosedOrder.isDedekindDomain_and_finite_classGroup | (intros; apply GlobalTheory.IntClosedOrder.isDedekindDomain_and_finite_classGroup <;> assumption)
end _root_.GlobalTheory.T
