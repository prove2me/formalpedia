-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace.tu_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:30:59.365513+00:00
-- url     : https://prove2.me/submissions/3a80e3e4-a5b7-41b3-88e0-0fa8c637d498

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_e7.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGenerators_ScalarEquivOfGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.ScalPairs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace
theorem _root_.solution (D : D7) (u : D.what₂.Word) : ((Tu D u : ℕ) : D.host.E) ≠ 0 := by
  rw [Ne, Nat.cast_eq_zero]
  exact (D.mem u).A.T_prime.ne_zero
end PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace
