-- Prove2me | solution 1 for MassDataLevelSSteps.haarIdxGlob_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:59:51.317678+00:00
-- url     : https://prove2.me/submissions/c90db0dd-cd02-4682-8483-2e4b18ebdcd3

import Mathlib
import Definitions.hex_42.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FinProjOpen
import Definitions.hex_40.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_SdUniq
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
import Theorems.hex_84.hex_00.Thm_MassDataLevelSSteps_finProjOpen_holds
import Theorems.hex_e1.hex_72.Thm_MassDataLevelSSteps_haarIdxGlob_of_finProj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
open scoped TensorProduct
namespace MassDataLevelSSteps
theorem _root_.solution : HaarIdxGlob :=
  haarIdxGlob_of_finProj finProjOpen_holds
end MassDataLevelSSteps
