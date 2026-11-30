-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.Hpk_ss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:40:44.393877+00:00
-- url     : https://prove2.me/submissions/3b87b796-98ee-4b4e-9356-576dc9f5d5b0

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_d2.hex_a1.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_Hpk_apply
import Theorems.hex_6c.hex_e5.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_piI_esI
import Theorems.hex_3e.hex_16.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_eI_ne_esI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution (a b : Fin r) : Hpk k r (esI k r a) (esI k r b) = 0 := by
  simp [Hpk_apply, piI_esI, (eI_ne_esI a b).symm]
end PI.UnitaryGroupMassFormula.DLm.NBk
