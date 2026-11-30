-- Prove2me | solution 1 for Formalism.L2.Th1.A.QuadraticFlow.der_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T10:20:19.001981+00:00
-- url     : https://prove2.me/submissions/96c7b5de-98d2-4dd6-82e5-a2c77e9ab093

import Definitions.hex_45.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementF
import Definitions.hex_ae.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FlowTwo
import Theorems.hex_db.hex_95.Thm_Formalism_L2_Th1_A_QuadraticFlow_der_add
import Theorems.hex_a0.hex_95.Thm_Formalism_L2_Th1_A_QuadraticFlow_der_zero
import Theorems.hex_d8.hex_d0.Thm_Formalism_L2_Th1_A_QuadraticFlow_der_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Formalism.L2.Th1.A.QuadraticFlow
variable {A : Type u} [CommRing A] {D : A → A}
namespace Formalism.L2.Th1.A.QuadraticFlow
theorem _root_.solution (h : IsDer D) (n : ℕ) : D (n : A) = 0 := by
  induction n with
  | zero => simpa using der_zero h
  | succ n ih => rw [Nat.cast_succ, der_add h, ih, der_one h, add_zero]
end Formalism.L2.Th1.A.QuadraticFlow
