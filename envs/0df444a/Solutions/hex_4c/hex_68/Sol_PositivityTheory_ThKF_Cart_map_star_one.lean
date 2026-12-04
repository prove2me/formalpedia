-- Prove2me | solution 1 for PositivityTheory.ThKF.Cart.map_star_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:04:00.405589+00:00
-- url     : https://prove2.me/submissions/7c66ffca-4a23-4724-a020-fbb2ea50d7da

import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_c8.hex_45.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanA
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.Cart
variable {R S : ℕ} {β : Type} [Fintype β] [DecidableEq β]
namespace PositivityTheory.ThKF.Cart
theorem _root_.solution {n : Type} [DecidableEq n] : (1 : Matrix n n ℂ).map star = 1 :=
  Matrix.map_one _ (star_zero _) (star_one _)
end PositivityTheory.ThKF.Cart
