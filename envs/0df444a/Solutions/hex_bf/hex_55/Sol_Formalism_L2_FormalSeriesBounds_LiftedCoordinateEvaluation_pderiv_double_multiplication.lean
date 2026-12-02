-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.pderiv_double_multiplication
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:09:26.721571+00:00
-- url     : https://prove2.me/submissions/851dc8b6-11ec-4ab3-8296-cf7ba5d77788

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Theorems.hex_89.hex_33.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_z0P0
import Theorems.hex_30.hex_1d.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_eval_multiplication_jacobian
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_lift_eval_multiplication
import Theorems.hex_79.hex_a3.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_pderiv_double_multiplication_jacobian
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv
import Theorems.hex_30.hex_77.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_jac_l
import Theorems.hex_4f.hex_65.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_eq_alg
import Theorems.hex_69.hex_19.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_mul
import Theorems.hex_13.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sum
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
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
theorem _root_.solution (Y : FBChart C V O dd) (n : ℕ) (k i : Fin dd) :
    pderiv C ((0 : Fin 2), i) (mm2 Y.B.G n k) = (n : PS C 2 dd) * ∑ m, evl Y n (J2 Y.B.G k m) * logJacobianTwoPoints Y m i := by
  rw [pderiv_double_multiplication_jacobian, jac_l, Matrix.smul_apply, Matrix.mul_apply, ev_eq_alg (z0_1 _ z0P0), map_nsmul,
    ← ev_eq_alg (z0_1 _ z0P0), ev_sum (z0_1 _ z0P0), nsmul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ev_mul (z0_1 _ z0P0), eval_multiplication_jacobian]
  unfold MulLFrob.cmp logJacobianTwoPoints
  rw [lift_eval_multiplication]
end Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
