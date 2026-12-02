-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.LineModel.holo_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:09:29.506383+00:00
-- url     : https://prove2.me/submissions/11f996ab-5414-4f86-8020-5a55d763005c

import Mathlib
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
import Definitions.hex_7d.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLinePartitionContinuousCoe
import Definitions.hex_07.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsOpenKappaOpenNeighbourhood
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
import Theorems.hex_28.hex_35.Thm_ReciprocityTheory_AnForm_M_holoOn_const
import Theorems.hex_70.hex_09.Thm_ReciprocityTheory_AnForm_M_holoOn_mono
import Theorems.hex_45.hex_fc.Thm_ReciprocityTheory_AnForm_M_holomorphicOn_finiteCoord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.LineModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.LineModel
theorem _root_.solution {V : Set (OnePoint ℂ)} (hV : V ⊆ Set.range ((↑) : ℂ → OnePoint ℂ)) (τ : Unit) (a b : Fin 2) :
    p1.HoloOn V fun y => frame τ y a b := by
  fin_cases a <;> fin_cases b
  · exact holoOn_const _ 1
  · exact holoOn_const _ 0
  · exact holoOn_mono holomorphicOn_finiteCoord hV
  · exact holoOn_const _ 1
end GlobalTheory.CompanionTheory.Ar.PB.LineModel
