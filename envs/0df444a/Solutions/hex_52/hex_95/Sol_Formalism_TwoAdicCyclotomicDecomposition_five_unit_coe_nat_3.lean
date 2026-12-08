-- Prove2me | solution 3 for Formalism.TwoAdicCyclotomicDecomposition.five_unit_coe_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:47:13.931987+00:00
-- url     : https://prove2.me/submissions/5f51ef61-65b1-4124-95cc-84a324bda49f

import Mathlib
import Definitions.hex_3c.hex_86.Def_Formalism_TameInertiaTowers_StatementGroup
import Definitions.hex_37.hex_31.Def_Formalism_TameInertiaTowers_CentralOrderTwo_TwoAdic
import Definitions.hex_b7.hex_f8.Def_Formalism_TameInertiaTowers_CentralOrderTwo_NegOneNeOneUnitsZmodFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.TwoAdicCyclotomicDecomposition
theorem solution (n : ℕ) : ((u5 n : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) = ((5 : ℕ) : ZMod (2 ^ n)) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ZMod; first | rfl | omega | ring | norm_num | simp_all | grind)
