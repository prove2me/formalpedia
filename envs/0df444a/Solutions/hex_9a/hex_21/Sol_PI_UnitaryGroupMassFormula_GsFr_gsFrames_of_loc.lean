-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.gsFrames_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:22:53.629523+00:00
-- url     : https://prove2.me/submissions/f6f3a080-8a7e-4fc3-8c32-b65a9cb289da

import Definitions.hex_9d.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLocal
import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Theorems.hex_f1.hex_f5.Thm_PI_UnitaryGroupMassFormula_GsFr_gfLocal_of
import Theorems.hex_5f.hex_36.Thm_PI_UnitaryGroupMassFormula_GsFr_gsFrames_of_local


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
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (hB : LocB) (hA : LocA) : GsFrames := gsFrames_of_local (gfLocal_of hB hA)
end PI.UnitaryGroupMassFormula.GsFr
