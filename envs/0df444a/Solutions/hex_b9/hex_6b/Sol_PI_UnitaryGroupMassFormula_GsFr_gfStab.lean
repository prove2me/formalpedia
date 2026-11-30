-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.gfStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:58:19.988738+00:00
-- url     : https://prove2.me/submissions/58271e3e-2a20-4d44-ac7d-80b8bb66c564

import Definitions.hex_dc.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermXGen
import Definitions.hex_5c.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PartEq
import Theorems.hex_ad.hex_24.Thm_PI_UnitaryGroupMassFormula_GsFr_isoCore
import Theorems.hex_07.hex_7c.Thm_PI_UnitaryGroupMassFormula_GsFr_gfStab_of_iso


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
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution : GfStab := gfStab_of_iso isoCore
end PI.UnitaryGroupMassFormula.GsFr
