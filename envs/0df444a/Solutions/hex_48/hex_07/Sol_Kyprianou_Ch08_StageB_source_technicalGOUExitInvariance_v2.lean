-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_technicalGOUExitInvariance_v2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T15:25:51.963311+00:00
-- url     : https://prove2.me/submissions/cdc28adc-0cdb-4cbb-9417-131cbfaaecca

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_85.hex_9d.Thm_Kyprianou_Ch08_tauPlus_congr
import Theorems.hex_90.hex_9e.Thm_Kyprianou_Ch08_gou_path_congr
import Theorems.hex_3d.hex_2b.Thm_Kyprianou_Ch08_gou_exit_congr_ae
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08
open Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : Kyprianou.Ch08.StageB.technicalGOUExitInvariance := by
  intro Ω _ P _
  unfold Kyprianou.Ch08.GOUExitVersionLawObligation
  intro M N y a _ hmr hind
  exact Kyprianou.Ch08.gou_exit_congr_ae hmr hind
