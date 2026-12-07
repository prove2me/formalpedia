-- Prove2me | solution 2 for PI.QnLevBasicsW.split_symm_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:41:58.871482+00:00
-- url     : https://prove2.me/submissions/13f0b89a-f20d-43b4-8436-e38bcd37284d

import Definitions.hex_5d.hex_38.Def_Formalism_FormalDegreeBessel_StatementRP
import Definitions.hex_4b.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_SplitInvInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.QnLevBasicsW
open Formalism.QuantumDeterminants
variable {k i r' : ℕ}
theorem solution (a : Fin (2 * r' + k + 1)) :
    ((split k i r').symm (Sum.inl a)).val = a.val + i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
