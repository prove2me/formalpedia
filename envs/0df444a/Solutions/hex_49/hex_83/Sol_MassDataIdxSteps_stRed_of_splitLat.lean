-- Prove2me | solution 1 for MassDataIdxSteps.stRed_of_splitLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:36:38.048267+00:00
-- url     : https://prove2.me/submissions/ffed2fb6-18ad-4268-b677-bab1056e2d4f

import Mathlib
import Definitions.hex_68.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfCore
import Definitions.hex_54.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PairMatrixSecondSplit
import Definitions.hex_8f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitTransport
import Definitions.hex_53.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PhiBijective
import Definitions.hex_67.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfSplitLat
import Theorems.hex_60.hex_43.Thm_MassDataIdxSteps_coreAll
import Theorems.hex_11.hex_76.Thm_MassDataIdxSteps_stRed_of_core
import Theorems.hex_1d.hex_53.Thm_MassDataIdxSteps_stResZ_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
namespace MassDataIdxSteps
theorem _root_.solution {D : D7} (X : HidaSetting D) (p : TypX X) (hS : StSplitLat X p) : StRed X p :=
  stRed_of_core X p (stResZ_holds X p) hS coreAll
end MassDataIdxSteps
