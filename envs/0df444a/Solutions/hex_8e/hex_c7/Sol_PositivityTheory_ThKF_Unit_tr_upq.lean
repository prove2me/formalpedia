-- Prove2me | solution 1 for PositivityTheory.ThKF.Unit.tr_upq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:14:47.781124+00:00
-- url     : https://prove2.me/submissions/62e0ae00-6f76-4b67-8011-6af0f263ad2e

import Definitions.hex_e2.hex_1d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsGreatestProperInvariantSubmoduleOfSide
import Definitions.hex_d8.hex_4c.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensMax
import Definitions.hex_9d.hex_73.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_UnitDef
import Definitions.hex_f7.hex_7a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCount
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_1c.hex_07.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLParity
import Definitions.hex_3c.hex_16.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_FockSecondActionMatrixUnitEq
import Theorems.hex_4f.hex_af.Thm_PositivityTheory_ThKF_Unit_Jm_sq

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
theorem _root_.solution {p q : ℕ} {Y : Mat p q} (h : Y ∈ upq p q) : starRingEnd ℂ Y.trace = -Y.trace := by
  have h1 : Jm p q * (Yᴴ * Jm p q + Jm p q * Y) = 0 := by rw [show _ + _ = (0 : Mat p q) from h, Matrix.mul_zero]
  have h2 := congrArg Matrix.trace h1
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_comm, Matrix.mul_assoc, Jm_sq, Matrix.mul_one, ← Matrix.mul_assoc, Jm_sq,
    Matrix.one_mul, Matrix.trace_conjTranspose, Matrix.trace_zero] at h2
  exact eq_neg_of_add_eq_zero_left h2
end PositivityTheory.ThKF.Unit
