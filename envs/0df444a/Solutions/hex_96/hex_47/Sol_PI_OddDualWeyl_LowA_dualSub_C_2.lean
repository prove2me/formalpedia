-- Prove2me | solution 2 for PI.OddDualWeyl.LowA.dualSub_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:13:55.329841+00:00
-- url     : https://prove2.me/submissions/9bc71ae8-e45f-4639-a04a-42bc40f62833

import Mathlib
import Definitions.hex_e6.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_JacRev
import Definitions.hex_48.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_MnrUpdateEqZero
import Definitions.hex_2e.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OddDualWeylJacobian_HighestWeightDualOf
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
open PI PI.OddDualWeyl PI.OddDualWeyl.LowA
variable {R : Type*} [CommRing R]
theorem solution {k : ℕ} (r : R) : dualSub R k (C r) = C r := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
