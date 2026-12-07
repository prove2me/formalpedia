-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.ScXuExists.coe_rankOneGL_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:15.366252+00:00
-- url     : https://prove2.me/submissions/b3184cfb-00a1-4a81-a518-44d1aa6dd8af

import Mathlib
import Definitions.hex_97.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_LinDefs
import Definitions.hex_78.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_LinBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScXuExists
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}
theorem solution (p q : Fin n → R) (c d : R) (h : c + d + c * d * (q ⬝ᵥ p) = 0) :
    (((rankOneUnitGL p q c d h)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 + d • vecMulVec p q := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
