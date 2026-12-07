-- Prove2me | solution 1 for PositivityTheory.ThKF0.Top.incM_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:59:44.979798+00:00
-- url     : https://prove2.me/submissions/b7e3740d-8cbb-41cb-ac57-a0ac8ea48aba

import Definitions.hex_d2.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvChange
import Definitions.hex_eb.hex_92.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvStmt
import Definitions.hex_ac.hex_db.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsAdaptedModelTwoPlanes
import Definitions.hex_e8.hex_c9.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EigenIntertwinerTwoPlanes
import Definitions.hex_4d.hex_06.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EigenIntertwinerSkewPlaneUnique
import Definitions.hex_68.hex_ad.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneHerm
import Definitions.hex_1b.hex_ac.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MapEqOfSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.ThKF0.Top
namespace PositivityTheory.ThKF0.Top
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) :
    incM F (1 : Matrix (Fin n) (Fin n) E) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)
end PositivityTheory.ThKF0.Top
