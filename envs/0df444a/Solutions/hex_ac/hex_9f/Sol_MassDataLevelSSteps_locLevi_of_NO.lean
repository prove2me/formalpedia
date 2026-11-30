-- Prove2me | solution 1 for MassDataLevelSSteps.locLevi_of_NO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:22:40.273728+00:00
-- url     : https://prove2.me/submissions/89e554f0-b44e-423c-9c93-833a203bf725

import Mathlib
import Definitions.hex_9f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ParabolicPreservesIsotropic
import Definitions.hex_c5.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviFixesAnisotropic
import Theorems.hex_1d.hex_96.Thm_MassDataLevelSSteps_leviComp_holds
import Theorems.hex_e0.hex_15.Thm_MassDataLevelSSteps_locLevi_of_comp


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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
variable {D : D7}
namespace MassDataLevelSSteps
theorem _root_.solution (hN : UnipotentIntegralInLevel) : LocLevi := locLevi_of_comp leviComp_holds hN
end MassDataLevelSSteps
