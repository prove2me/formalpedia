-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.Lifts.FLW.herm_add_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:03:43.627904+00:00
-- url     : https://prove2.me/submissions/2cf3df3a-6e5d-4e92-a68d-1b1204f6ec36

import Definitions.hex_02.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFramesCut
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_78.hex_a5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_ReverseCauchySchwarzHolds
import Definitions.hex_08.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFlWitt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Lifts
open PI.UnitaryGroupMassFormula.DLm.Lifts.FLW
variable {n : ℕ}
namespace PI.UnitaryGroupMassFormula.DLm.Lifts.FLW
theorem _root_.solution (H : Matrix (Fin n) (Fin n) ℂ) (u w w' : Fin n → ℂ) :
    herm H u (w + w') = herm H u w + herm H u w' := by
  simp [herm, star_add, add_dotProduct]
end PI.UnitaryGroupMassFormula.DLm.Lifts.FLW
