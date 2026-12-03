-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel.hyps_projLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:00:17.550162+00:00
-- url     : https://prove2.me/submissions/660000b8-dc77-476c-980a-eb5d56a607f1

import Mathlib
import Definitions.hex_99.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NefRR_f3eaf21d18fd7df8
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
import Definitions.hex_90.hex_1b.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__ProjLineLimit_d0f80322312d4c63
import Theorems.hex_b0.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IsArithVar_eq_of_le_572a15314c7c
import Theorems.hex_27.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_birational_y_fdd488b9eb35
import Theorems.hex_9a.hex_13.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_genDeg_y_3b384754cee3
import Theorems.hex_92.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isArithVar_y__5050707623b3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel Filter Topology
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
open ProjLine
namespace GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel
theorem _root_.solution :
    IsArithVar (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) (1 + 1) ∧ Birational (ι := GlobalTheory (Fin 2)) y ∧
      NefOnGenericDeg (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) (fun _ => 1) ∧
      genDeg (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) 1 (fun _ => 1) = 1 := by
  refine ⟨isArithVar_y', birational_y, ?_, genDeg_y⟩
  intro W hW hPW
  rw [← IsArithVar.eq_of_le isArithVar_y' hW hPW, genDeg_y]
  norm_num
end GlobalTheory.CompanionTheory.Ar.Pub.NefRRModel
