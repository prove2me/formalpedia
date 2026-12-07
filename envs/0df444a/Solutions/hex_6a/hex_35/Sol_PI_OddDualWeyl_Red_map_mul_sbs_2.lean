-- Prove2me | solution 2 for PI.OddDualWeyl.Red.map_mul_sbs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:51:55.556912+00:00
-- url     : https://prove2.me/submissions/48b60368-df57-43d8-a569-90466de49018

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
theorem solution (A M N : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k × Fin k) R)) :
    (M * N).map (sbs A) = M.map (sbs A) * N.map (sbs A) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
