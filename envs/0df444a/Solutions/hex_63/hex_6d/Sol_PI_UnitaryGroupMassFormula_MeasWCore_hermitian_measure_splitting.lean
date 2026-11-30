-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.MeasWCore.hermitian_measure_splitting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:32:44.537805+00:00
-- url     : https://prove2.me/submissions/8d23891e-b43a-421f-a2d6-88be44a2c4a4

import Mathlib
import Definitions.hex_aa.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_MapSplitEq
import Definitions.hex_70.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousHAIff
import Definitions.hex_52.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_MemSpanRIffSplit
import Definitions.hex_86.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContinuousMeasureSplitting
import Definitions.hex_60.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ProductDecompositionHolds
import Definitions.hex_5a.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_HermitianMeasureSplitting
import Theorems.hex_32.hex_f0.Thm_PI_UnitaryGroupMassFormula_MeasWCore_continuous_haMap
import Theorems.hex_93.hex_09.Thm_PI_UnitaryGroupMassFormula_MeasWCore_mem_Hsub_iff
import Theorems.hex_18.hex_27.Thm_PI_UnitaryGroupMassFormula_MeasWCore_splT_bijective
import Theorems.hex_d3.hex_d9.Thm_PI_UnitaryGroupMassFormula_MeasWCore_splitA_injective
import Theorems.hex_e8.hex_51.Thm_PI_UnitaryGroupMassFormula_MeasWCore_splitEquiv
import Theorems.hex_a1.hex_94.Thm_PI_VolSemiDirect_W_Lc_finite_nf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.MeasWCore
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures NumberField
namespace PI.UnitaryGroupMassFormula.MeasWCore
theorem _root_.solution : SplitH := by
  intro F E _ _ _ _ _ σ n J r P T _ _ _
  have : Module.Finite F E := PI.VolSemiDirect.W.Lc.finite_nf F E
  exact splitEquiv _ _ _ (splitA_injective σ J splT_bijective.1)
    (continuous_haMap σ J (fstA F) (continuous_tensMap (AF F) _ continuous_fstA))
    (continuous_haMap σ J (sndA F) (continuous_tensMap (AF F) _ continuous_sndA))
    (mem_Hsub_iff σ J splT_bijective.1 P)
end PI.UnitaryGroupMassFormula.MeasWCore
