-- Prove2me | solution 2 for PI.OddDualWeyl.Red.rowAct_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:06.778422+00:00
-- url     : https://prove2.me/submissions/7cb8ff76-da35-4cf9-983f-7e85a888de8c

import Mathlib
import Definitions.hex_e6.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_JacRev
import Definitions.hex_0b.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_AevalMulHomog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
noncomputable section
open PI PI.OddDualWeyl PI.OddDualWeyl.Red
variable {R : Type*} [CommRing R] {k : ℕ}
theorem solution (g : Matrix (Fin k) (Fin k) R) : rowAct R g = sbs (cM g * genM R k) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
