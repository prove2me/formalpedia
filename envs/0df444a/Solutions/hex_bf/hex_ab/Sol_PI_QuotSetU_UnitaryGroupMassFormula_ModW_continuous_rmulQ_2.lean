-- Prove2me | solution 2 for PI.QuotSetU.UnitaryGroupMassFormula.ModW.continuous_rmulQ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:49:18.502841+00:00
-- url     : https://prove2.me/submissions/0cf46465-1793-4fe6-8a4b-676c1a96047b

import Definitions.hex_51.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_SsetGroup
import Definitions.hex_66.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_ModBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal
noncomputable section
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.ModW
open PI
variable {m : ℕ}
variable {G : Set (Matrix (Fin m) (Fin m) ℂ)} {hG : IsMatGroup G}
open MG
theorem solution (a : Matrix (Fin m) (Fin m) ℂ) : Continuous (rmulQ (m := m) a) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
