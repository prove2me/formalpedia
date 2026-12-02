-- Prove2me | solution 1 for QEC.Distillation.bk05TCompleteSemanticSchedule_preparedInput_eq_run_preparedInput
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:24:37.211137+00:00
-- url     : https://prove2.me/submissions/b82b6168-f809-4969-a5df-51dbc74483dd

import Theorems.hex_9e.hex_5e.Thm_QEC_Distillation_bk05TCompleteSemanticSchedule_rootInput_eq_noisyInput
import Definitions.hex_ac.hex_7d.Def_QEC_Distillation_FiveQubitT_Postselection
import Definitions.hex_d3.hex_77.Def_QEC_Distillation_MagicStateThreshold_Universality
set_option autoImplicit false
noncomputable section
universe u v
open QEC
open QEC.Distillation
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open GeneratedUniversality
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators Matrix.Norms.Elementwise

/- Adapted from QudeLeap/Lean-QECert (Apache-2.0), commit 4a64933303628b4f94c4567347e86636853f64a4, QEC/Distillation/MagicStateThreshold/Universality.lean. Changes: platform dependency imports and top-level solution name. -/
theorem solution
    (rho : DensityOperator QubitSpace)
    (hthreshold : tInitialError rho < BK05T.bk05TThreshold) (depth : Nat) :
    BK05TSemanticSchedule.preparedInput
        (bk05TCompleteSemanticSchedule rho hthreshold (depth + 1)) =
      (BK05T.fiveQubitDistillationRun (tIteration rho depth)
        (tIteration_bounds rho hthreshold depth).1
        (tIteration_le_one rho hthreshold depth)).prepareInput
        ((BK05T.fiveQubitDistillationRun (tIteration rho depth)
          (tIteration_bounds rho hthreshold depth).1
          (tIteration_le_one rho hthreshold depth)).noisyInput) := by
  change BK05T.fiveQubitPrepareInput
      (BK05TSemanticSchedule.rootInput
        (bk05TCompleteSemanticSchedule rho hthreshold (depth + 1))) =
    BK05T.fiveQubitPrepareInput
      ((BK05T.fiveQubitDistillationRun (tIteration rho depth)
        (tIteration_bounds rho hthreshold depth).1
        (tIteration_le_one rho hthreshold depth)).noisyInput)
  rw [bk05TCompleteSemanticSchedule_rootInput_eq_noisyInput rho hthreshold depth]
