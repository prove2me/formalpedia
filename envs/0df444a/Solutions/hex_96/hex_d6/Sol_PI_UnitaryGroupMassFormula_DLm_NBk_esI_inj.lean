-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.esI_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:15:37.227773+00:00
-- url     : https://prove2.me/submissions/ad799829-495f-47b2-b2a0-326da6ea116d

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV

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
theorem _root_.solution (a b : Fin r) : esI k r a = esI k r b ↔ a = b := by
  rw [Fin.ext_iff, Fin.ext_iff, esI_val, esI_val]
  constructor <;> intro h <;> omega
end PI.UnitaryGroupMassFormula.DLm.NBk
