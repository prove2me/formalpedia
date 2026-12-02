-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.dE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:14:21.172253+00:00
-- url     : https://prove2.me/submissions/10be5e76-689b-46f9-9926-f2e88bec50f9

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Theorems.hex_b6.hex_31.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_pderiv_pt_ne
import Theorems.hex_68.hex_8f.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_dh_eq
import Theorems.hex_86.hex_ba.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_constant_zero_double_multiplication
import Theorems.hex_fa.hex_b9.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_evl_Az
import Theorems.hex_bf.hex_55.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_pderiv_double_multiplication
import Theorems.hex_98.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_gk_eq
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv
import Theorems.hex_69.hex_19.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_mul
import Theorems.hex_4c.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sub
import Theorems.hex_13.hex_7f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sum
import Theorems.hex_d7.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_eval_pair
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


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
theorem _root_.solution (Y : FBChart C V O dd) (i : Fin dd) :
    pderiv C ((0 : Fin 2), i) (evl Y V.l Y.h - (V.l : C) • Y.h) =
      (V.l : PS C 2 dd) * ∑ m, (Pm Y m - evl Y V.l (Pm Y m)) * logJacobianTwoPoints Y m i := by
  have h1 : pderiv C ((0 : Fin 2), i) (evl Y V.l Y.h) =
      (V.l : PS C 2 dd) * ∑ m, evl Y V.l (Dh Y m) * logJacobianTwoPoints Y m i := by
    unfold evl
    rw [pderiv_eval_pair (constant_zero_double_multiplication Y V.l)]
    rw [(Finset.sum_eq_zero fun k _ => by
        show _ * pderiv C _ (pt C (n := 2) dd 1 k) = 0
        rw [pderiv_pt_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0), mul_zero] :
      ∑ k, ev (n := 2) ![mm2 Y.B.G V.l, P1] (pderiv C ((1 : Fin 2), k) Y.h) *
        pderiv C ((0 : Fin 2), i) ((![mm2 Y.B.G V.l, P1] : Fin 2 → Pt C 2 dd) 1 k) = 0), add_zero]
    have e : ∀ k, ev (n := 2) ![mm2 Y.B.G V.l, P1] (pderiv C ((0 : Fin 2), k) Y.h) *
        pderiv C ((0 : Fin 2), i) ((![mm2 Y.B.G V.l, P1] : Fin 2 → Pt C 2 dd) 0 k) =
        (V.l : PS C 2 dd) * ∑ m, evl Y V.l (gk Y k) * evl Y V.l (J2 Y.B.G k m) * logJacobianTwoPoints Y m i := by
      intro k
      show _ * pderiv C ((0 : Fin 2), i) (mm2 Y.B.G V.l k) = _
      rw [pderiv_double_multiplication, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold gk evl
      ring
    rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold Dh evl
    rw [ev_sum (constant_zero_double_multiplication Y V.l), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ev_mul (constant_zero_double_multiplication Y V.l)]
  have h2 : pderiv C ((0 : Fin 2), i) ((V.l : C) • Y.h) = (V.l : PS C 2 dd) * ∑ m, Dh Y m * logJacobianTwoPoints Y m i := by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, nsmul_eq_mul, ← gk_eq]
    rfl
  rw [map_sub, h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← sub_mul, dh_eq, evl, ev_sub (constant_zero_double_multiplication Y V.l), ← evl, ← evl, evl_Az]
  ring
end Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
