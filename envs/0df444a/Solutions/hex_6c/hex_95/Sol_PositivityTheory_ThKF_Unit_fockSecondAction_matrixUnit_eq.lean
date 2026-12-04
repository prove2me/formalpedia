-- Prove2me | solution 1 for PositivityTheory.ThKF.Unit.fockSecondAction_matrixUnit_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:53:51.636378+00:00
-- url     : https://prove2.me/submissions/31d41d99-e167-42b7-82bb-6bd8c7d2e513

import Definitions.hex_e2.hex_1d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsGreatestProperInvariantSubmoduleOfSide
import Definitions.hex_d8.hex_4c.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensMax
import Definitions.hex_9d.hex_73.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_UnitDef
import Definitions.hex_f7.hex_7a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCount
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_1c.hex_07.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLParity
import Definitions.hex_3c.hex_16.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_FockSecondActionMatrixUnitEq
import Theorems.hex_9a.hex_22.Thm_PositivityTheory_ThKF_Unit_omAct_eq
import Theorems.hex_34.hex_ad.Thm_PositivityTheory_KReal_omAct_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.Unit
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.ThK PiTensorProduct
namespace PositivityTheory.ThKF.Unit
theorem _root_.solution (p q r s : ℕ) : FockH1Action.fockAct2 p q r s = fockAct2 p q r s := by
  rw [FockH1Action.fockAct2, fockAct2, omAct_eq]
end PositivityTheory.ThKF.Unit
