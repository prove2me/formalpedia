-- Prove2me | solution 1 for PositivityTheory.ThKG.Tow.leviEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:15.853434+00:00
-- url     : https://prove2.me/submissions/20d11c80-dce6-492c-840f-5d4e83374d91

import Definitions.hex_68.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneHerm
import Definitions.hex_64.hex_4b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_PlaneRemovalConfiguration
import Definitions.hex_41.hex_40.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PolDense
import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_30.hex_41.Def_Development_WeilBound_ThetaLifts_TowerModels_ExistsRefl
import Definitions.hex_a9.hex_d7.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviEx
import Theorems.hex_93.hex_96.Thm_PositivityTheory_ThKG_Tow_Levi_exists_levi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Levi
namespace PositivityTheory.ThKG.Tow
theorem _root_.solution : PositivityTheory.ThKG.LeviEx := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB hW hH h₁ => exists_levi hB hW hH 1 h₁
end PositivityTheory.ThKG.Tow
