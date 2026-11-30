-- Prove2me | solution 1 for MassDataLevelSSteps.k2vOpenS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:42:07.682244+00:00
-- url     : https://prove2.me/submissions/72f0e637-c0d5-40c8-a5c7-ca86b005a977

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_17.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ConjugateLevelOpenUnitary
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_2a.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_HaarIdxGlobOfFinProj
import Theorems.hex_96.hex_b6.Thm_MassDataLevelSSteps_conjugate_level_isOpen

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
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge PI.MassDataKppVolLemmas
open Formalism.MainNotions.S (AutInst)
open scoped TensorProduct
namespace MassDataLevelSSteps
theorem _root_.solution (hP : FinProjOpen) (hE : EvalVOpen) : ParabolicLevelOpenLocal := by
  intro D X hb hK _ hL w p
  exact ((hE X.B.I p.1) _ (conjugate_level_isOpen hP X hb hK hL w)).preimage continuous_subtype_val
end MassDataLevelSSteps
