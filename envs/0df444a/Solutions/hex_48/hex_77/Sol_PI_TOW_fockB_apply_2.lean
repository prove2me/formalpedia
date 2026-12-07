-- Prove2me | solution 2 for PI.TOW.fockB_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:24.134346+00:00
-- url     : https://prove2.me/submissions/d15beb31-0714-4a3c-acf7-de09a8334082

import Mathlib
import Definitions.hex_cf.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorOperator_Development
import Definitions.hex_51.hex_06.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TensorOperator_FockLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open PI PI.TOW
open PI.TO
variable {σ R : Type*} [CommRing R]
theorem solution (f g : MvPolynomial σ R) : fockB σ R f g = fockR f g := by 
  rfl
