-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.aps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:40:52.517898+00:00
-- url     : https://prove2.me/submissions/6704ead8-30eb-4f75-bc00-bb3a0c8b6c15

import Definitions.hex_c4.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_LocBCore
import Definitions.hex_86.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PhiMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {V : Type*} [AddCommGroup V] (a b : V) : a + (b - a) = b := by
  exact add_sub_cancel a b
end PI.UnitaryGroupMassFormula.GsFr
