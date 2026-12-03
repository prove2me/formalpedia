-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.MeasWCore.product_decomposition_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:01:23.152048+00:00
-- url     : https://prove2.me/submissions/ac58000e-f46f-4158-99a2-ca6985604df9

import Mathlib
import Definitions.hex_93.hex_77.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ContSplit
import Definitions.hex_0c.hex_97.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LevelKSplit
import Definitions.hex_60.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_ProductDecompositionHolds
import Theorems.hex_f4.hex_fe.Thm_PI_UnitaryGroupMassFormula_MeasWCore_amb_eq_map_mul_of_lintegral
import Theorems.hex_d6.hex_7a.Thm_level_s_all_split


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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField
namespace PI.UnitaryGroupMassFormula.MeasWCore
theorem _root_.solution : SProd := by
  intro F E _ _ _ _ _ σ n J r P T hCM hJ hStd μNf μHf hN hH
  obtain ⟨⟨μS, hμS, hprod⟩, -⟩ := level_s_all_split F E σ hCM n J hJ hJ r P T hStd ∅ ∅ ∅
    (by simp [PI.LevelKSplit.Adapted]) μNf hN μHf hH
  refine ⟨μS, hμS, ?_⟩
  have := hN
  have := hH
  exact amb_eq_map_mul_of_lintegral μS μNf μHf hprod
end PI.UnitaryGroupMassFormula.MeasWCore
