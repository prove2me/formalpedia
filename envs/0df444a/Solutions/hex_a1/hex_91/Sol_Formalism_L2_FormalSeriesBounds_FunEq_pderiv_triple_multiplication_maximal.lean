-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.pderiv_triple_multiplication_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:09:26.140587+00:00
-- url     : https://prove2.me/submissions/7795e32b-30fd-4181-9653-a92710a2e861

import Definitions.hex_29.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_TripleMultiplicationConstantCoeff
import Definitions.hex_8a.hex_e6.Def_Formalism_LocalToGlobal_CharacterGerms_PderivTripleMultiplicationMaximal
import Theorems.hex_3c.hex_a8.Thm_Formalism_L2_FormalSeriesBounds_FunEq_pderiv_triple_multiplication
import Theorems.hex_37.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_mulL_int
import Theorems.hex_f2.hex_7c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_multiplication_constantCoeff_zero
import Theorems.hex_f3.hex_8e.Thm_Formalism_L2_FormalSeriesBounds_FunEq_z0p3
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv
import Theorems.hex_a0.hex_06.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mms_l_mul
import Theorems.hex_7f.hex_c1.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_JF_int
import Theorems.hex_bc.hex_c5.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_JL_int
import Theorems.hex_30.hex_77.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_jac_l
import Theorems.hex_4f.hex_65.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_eq_alg
import Theorems.hex_5f.hex_a0.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_X
import Theorems.hex_cd.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_ev
import Theorems.hex_70.hex_df.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_mul
import Theorems.hex_09.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_sum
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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
  ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution (Y : FBChart C V O dd) (k i : Fin dd) : MaximalIdealCongruence.MMS V (pderiv C ((0 : Fin 3), i) (m3 Y.B.G V.l k)) := by
  rw [pderiv_triple_multiplication, jac_l, Matrix.smul_apply, ev_eq_alg (z0_1 _ (z0p3 0)), map_nsmul, ← ev_eq_alg (z0_1 _ (z0p3 0)),
    nsmul_eq_mul]
  refine MaximalIdealCongruence.mms_l_mul (intS_ev (z0_1 _ (z0p3 0)) (fun k' j => by fin_cases k'; exact intS_X _) ?_)
  rw [Matrix.mul_apply]
  refine intS_sum _ fun j _ => intS_mul ?_ (JL_int Y j i)
  refine intS_ev (z0_1 _ (multiplication_constantCoeff_zero Y.B.G V.l)) (fun k' j' => ?_) (JF_int Y k j)
  fin_cases k'
  exact mulL_int Y.B.G Y.intF V.l j'
end Formalism.L2.FormalSeriesBounds.FunEq
