-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.SS_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:57:56.76019+00:00
-- url     : https://prove2.me/submissions/c9eba128-d895-4da5-a22b-d6ebc66d25f6

import Definitions.hex_f5.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_IndexRaiseFirst
import Definitions.hex_29.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_TripleMultiplicationConstantCoeff
import Theorems.hex_62.hex_56.Thm_Formalism_L2_FormalSeriesBounds_Agr_trans
import Theorems.hex_b6.hex_31.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_pderiv_pt_ne
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv
import Theorems.hex_d7.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_eval_pair
import Theorems.hex_59.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pp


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
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution (G : FGLaw C dd) (i j : Fin dd) : pderiv C ((0 : Fin 3), i) (SS G j) = 0 := by
  show pderiv C ((0 : Fin 3), i) (ev (n := 3) ![p3 1, p3 2] (G.F j)) = 0
  rw [pderiv_eval_pair (z0_pp 1 2)]
  refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun m _ => ?_) (Finset.sum_eq_zero fun m _ => ?_)).trans
    (add_zero 0)
  · show _ * pderiv C _ (pt C (n := 3) dd 1 m) = 0
    rw [LiftedCoordinateEvaluation.pderiv_pt_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0), mul_zero]
  · show _ * pderiv C _ (pt C (n := 3) dd 2 m) = 0
    rw [LiftedCoordinateEvaluation.pderiv_pt_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0), mul_zero]
end Formalism.L2.FormalSeriesBounds.FunEq
