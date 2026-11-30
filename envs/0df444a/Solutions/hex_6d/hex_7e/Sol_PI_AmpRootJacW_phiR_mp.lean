-- Prove2me | solution 1 for PI.AmpRootJacW.phiR_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:14:32.616921+00:00
-- url     : https://prove2.me/submissions/4ef3c823-53a1-40b9-8ddf-456df76ea7ce

import Definitions.hex_11.hex_fd.Def_Formalism_PeriodIntegrals_AmpRoot
import Definitions.hex_89.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_SUpPowEqZero
import Definitions.hex_55.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_BlkLt
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Theorems.hex_59.hex_c9.Thm_PI_AmpRootJacW_rootPat_lt
import Theorems.hex_b0.hex_25.Thm_PI_AmpRootJacW_norm_cU
import Theorems.hex_52.hex_db.Thm_PI_AmpRootJacW_phi_mp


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
theorem _root_.solution (p : Point ℂ (r + 1)) : MeasurePreserving (phiR p) volume volume :=
  phi_mp _ (rootPat_lt p) (tauE p) (cU p) (norm_cU p)
end PI.AmpRootJacW
