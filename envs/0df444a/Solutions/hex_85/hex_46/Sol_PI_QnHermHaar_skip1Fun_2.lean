-- Prove2me | solution 2 for PI.QnHermHaar.skip1Fun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:35:12.601481+00:00
-- url     : https://prove2.me/submissions/fa440417-22b5-4b40-893c-bb24c4faa860

import Definitions.hex_4e.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_Development
import Definitions.hex_b3.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_NestedMinorExpansionOneZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open PI PI.QnHermHaar
open Formalism.REAL Formalism.FourierDecayAlt.Q
theorem solution {t : ℕ} (i : Fin (t + 1)) : (skip1 i : Fin t → Fin (t + 1)) = i.succAbove := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
