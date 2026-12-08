-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.UnimodLocStd.rep_omega2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:31:03.013517+00:00
-- url     : https://prove2.me/submissions/1257e2dc-2048-4178-a04b-210967fcd158

import Definitions.hex_5e.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepBasic
import Definitions.hex_fc.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularLocalStandard_RepArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UnimodLocStd
open PI.ULS
variable (a : ℕ) (b c : ℤ) (d : ℕ) (ha : 0 < a) (hd : 0 < d) (lam : ℂ) (hlam : lam ≠ 0)
theorem solution : (cmL a b d ha hd lam hlam).ω₂ = lam * cmTheta b d := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
