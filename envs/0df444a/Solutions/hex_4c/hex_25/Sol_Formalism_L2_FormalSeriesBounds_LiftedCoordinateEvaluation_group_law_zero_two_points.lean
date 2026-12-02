-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.group_law_zero_two_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:03:48.161076+00:00
-- url     : https://prove2.me/submissions/e6f3e5b3-9060-4802-8529-5cb3ca83e57c

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Theorems.hex_89.hex_33.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_z0P0
import Theorems.hex_68.hex_1f.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_lift_eval_two_points
import Theorems.hex_08.hex_cc.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_eval_lifted_coordinate
import Theorems.hex_79.hex_ec.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_lift_eval_zero
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_f1.hex_d5.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_constant_zero_first_then_zero
import Theorems.hex_bf.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_formalGroupLaw_ev_x_zero
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
theorem _root_.solution (G : FGLaw C dd) (k : Fin dd) : ev (n := 2) ![P0, 0] (G.F k) = (P0 : Pt C 2 dd) k := by
  have h := congrArg (ev ![(P0 : Pt C 2 dd)]) (formalGroupLaw_ev_x_zero G k)
  rw [lift_eval_two_points constant_zero_first_then_zero, ev_X (z0_1 _ z0P0) 0 k] at h
  rw [show (P0 : Pt C 2 dd) k = (![(P0 : Pt C 2 dd)] : Fin 1 → Pt C 2 dd) 0 k from rfl, ← h]
  congr 1
  funext k' j
  fin_cases k'
  · exact (eval_lifted_coordinate j).symm
  · exact (lift_eval_zero j).symm
end Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
