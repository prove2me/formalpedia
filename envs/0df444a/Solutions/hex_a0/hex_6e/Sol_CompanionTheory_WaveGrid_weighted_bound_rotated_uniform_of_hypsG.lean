-- Prove2me | solution 1 for CompanionTheory.WaveGrid.weighted_bound_rotated_uniform_of_hypsG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:22:00.41961+00:00
-- url     : https://prove2.me/submissions/0998ebb7-04e7-4131-9f31-22db769752e2

import Definitions.hex_a0.hex_29.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WeightedBoundRotatedUniformOfCubicThreshold
import Definitions.hex_d6.hex_70.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WaveInputsOfHypothesesGlobal
import Definitions.hex_f4.hex_bb.Def_CompanionTheory_AutomorphicTheory_RankOneTori_FrameBesselBoundOfLargeConstants
import Definitions.hex_85.hex_cd.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_WeightedBoundRotatedUniformOfHypsG
import Theorems.hex_43.hex_39.Thm_CompanionTheory_WaveGrid_WEnd_wave_inputs_of_hypotheses_global
import Theorems.hex_9f.hex_84.Thm_CompanionTheory_WaveGrid_uniform_bessel_rank_three_of_inputs
import Theorems.hex_bc.hex_34.Thm_Formalism_MainStatements_RankOne_one_bessel_torus_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid
namespace CompanionTheory.WaveGrid
theorem _root_.solution (H : BranchingSupport.HypsG) : Formalism.MainNotions.RotatedPoints.WeightedBoundRotatedUniform :=
  uniform_bessel_rank_three_of_inputs (WEnd.wave_inputs_of_hypotheses_global H) fun D => Formalism.MainStatements.RankOne.one_bessel_torus_bound D (le_refl 100)
end CompanionTheory.WaveGrid
