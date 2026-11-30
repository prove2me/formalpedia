-- Prove2me | solution 1 for PI.AmpRootJacW.sum_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:47:44.925332+00:00
-- url     : https://prove2.me/submissions/1e87fa56-446b-48b1-b41e-16ceeff33183

import Definitions.hex_11.hex_fd.Def_Formalism_PeriodIntegrals_AmpRoot
import Definitions.hex_89.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_SUpPowEqZero
import Definitions.hex_55.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_BlkLt
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open PI PI.AmpRootJacW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
namespace PI.AmpRootJacW
theorem _root_.solution (p : Point ℂ (r + 1)) : (p.1.map Prod.snd).sum = r + 1 := p.2.2
end PI.AmpRootJacW
