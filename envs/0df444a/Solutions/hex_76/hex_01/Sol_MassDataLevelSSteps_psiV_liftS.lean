-- Prove2me | solution 1 for MassDataLevelSSteps.psiV_liftS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:10:52.15581+00:00
-- url     : https://prove2.me/submissions/3f3a9aae-f9c3-4414-a760-430f19f78d27

import Mathlib
import Definitions.hex_c5.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviFixesAnisotropic
import Definitions.hex_dd.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviInt
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_93.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_K2uGrpHolds
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
import Definitions.hex_59.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NLevelHolds
import Definitions.hex_8f.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_UnipotentIntegralInLevel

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
open Matrix
variable (I : Formalism.MainNotions.S.AutInst)
namespace MassDataLevelSSteps
theorem _root_.solution (p v : HeightOneSpectrum (𝓞 I.F)) (c : Fv I.F p ⊗[I.F] I.E) :
    PI.FinKW.psiV I v (liftS I p c) = PI.MassDataKppVolLemmas.tV I v (PI.MassDataKppVolLemmas.thetaP I p c) := by
  unfold liftS PI.FinKW.psiV
  rw [AlgHom.comp_apply]
  erw [AlgEquiv.apply_symm_apply]
  rfl
end MassDataLevelSSteps
