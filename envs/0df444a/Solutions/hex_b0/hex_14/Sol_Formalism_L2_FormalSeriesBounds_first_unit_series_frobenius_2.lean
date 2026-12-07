-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.first_unit_series_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:55:12.131398+00:00
-- url     : https://prove2.me/submissions/b33f779a-4bcb-4c1b-b433-4062bbd30696

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Theorems.hex_89.hex_33.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_z0P0
import Theorems.hex_bc.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_constant_zero_lift_triple
import Theorems.hex_86.hex_ba.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_constant_zero_double_multiplication
import Theorems.hex_5c.hex_02.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_dE
import Theorems.hex_c6.hex_51.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_double_multiplication_integral
import Theorems.hex_ed.hex_14.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_height_multiple_constantCoeff
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv
import Theorems.hex_e5.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_of_natCast_mul
import Theorems.hex_a0.hex_06.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mms_l_mul
import Theorems.hex_bc.hex_c5.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_JL_int
import Theorems.hex_af.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_h_const
import Theorems.hex_5f.hex_a0.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_X
import Theorems.hex_0c.hex_a8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_add
import Theorems.hex_cd.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_ev
import Theorems.hex_70.hex_df.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_mul
import Theorems.hex_a6.hex_52.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_neg
import Theorems.hex_dd.hex_1c.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_pderiv
import Theorems.hex_09.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_sum
import Theorems.hex_7a.hex_31.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_zero
import Theorems.hex_f8.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_expS
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_19.hex_1c.Thm_Formalism_L2_FormalSeriesBounds_first_unit_series_integral
import Theorems.hex_dd.hex_01.Thm_ReciprocityTheory_PGsh_Up_u1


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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open LiftedCoordinateEvaluation MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution : FirstUnitSeriesFrobenius := by
  intro C _ _ V O _ _ dd Y μ hμ
  obtain ⟨i, hi⟩ := hμ
  have hu : Y.u1 = FB.expS C (evl Y V.l Y.h - (V.l : C) • Y.h) := rfl
  have hE0 : constantCoeff (evl Y V.l Y.h - (V.l : C) • Y.h) = 0 := by
    rw [map_sub, show (V.l : C) • Y.h = ((V.l : ℕ) : PS C 2 dd) * Y.h by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul], map_mul, PartialDerivEval.h_const, mul_zero, sub_zero]
    exact FirstUnitSeriesIntegrality.height_multiple_constantCoeff Y V.l
  have hd : pderiv C ((0 : Fin 2), i) Y.u1 =
      (V.l : PS C 2 dd) * (Y.u1 * ∑ m, (Pm Y m - evl Y V.l (Pm Y m)) * logJacobianTwoPoints Y m i) := by
    rw [hu, PartialDerivEval.pderiv_expS hE0, dE, ← hu]; ring
  have hint : IntS V (Y.u1 * ∑ m, (Pm Y m - evl Y V.l (Pm Y m)) * logJacobianTwoPoints Y m i) := by
    refine PartialDerivEval.intS_mul (first_unit_series_integral C V O dd Y)
      (PartialDerivEval.intS_sum _ fun m _ => PartialDerivEval.intS_mul ?_ ?_)
    · have hP : IntS V (Pm Y m) := by
        refine PartialDerivEval.intS_ev constant_zero_lift_triple (fun k j => ?_) (PartialDerivEval.intS_pderiv Y.intPh1 _)
        fin_cases k
        · exact PartialDerivEval.intS_X _
        · exact PartialDerivEval.intS_zero
        · exact PartialDerivEval.intS_X _
      have hP' : IntS V (evl Y V.l (Pm Y m)) := by
        refine PartialDerivEval.intS_ev (constant_zero_double_multiplication Y V.l) (fun k j => ?_) hP
        fin_cases k
        · exact FirstUnitSeriesIntegrality.double_multiplication_integral Y.B.G Y.intF V.l j
        · exact PartialDerivEval.intS_X _
      rw [sub_eq_add_neg]
      exact PartialDerivEval.intS_add hP (PartialDerivEval.intS_neg hP')
    · refine PartialDerivEval.intS_ev (PartialDerivEval.z0_1 _ z0P0) (fun k j => ?_) (MulLFrob.JL_int Y m i)
      fin_cases k
      exact PartialDerivEval.intS_X _
  have hmms : MaximalIdealCongruence.MMS V (pderiv C ((0 : Fin 2), i) Y.u1) := by
    rw [hd]; exact MaximalIdealCongruence.mms_l_mul hint
  have hm0 : μ ((0 : Fin 2), i) ≠ 0 := fun h => hi (h ▸ dvd_zero _)
  set ν := μ - Finsupp.single ((0 : Fin 2), i) 1 with hν
  have hνμ : ν + Finsupp.single ((0 : Fin 2), i) 1 = μ := by
    rw [hν]; refine tsub_add_cancel_of_le ?_
    rw [Finsupp.single_le_iff]; omega
  have hνi : ν ((0 : Fin 2), i) + 1 = μ ((0 : Fin 2), i) := by
    rw [← hνμ, Finsupp.add_apply, Finsupp.single_eq_same]
  have hc := hmms ν
  rw [coeff_pderiv, hνμ] at hc
  have hmC : ((ν ((0 : Fin 2), i) : C) + 1) = ((μ ((0 : Fin 2), i) : ℕ) : C) := by
    rw [← hνi]; push_cast; ring
  rw [hmC, mul_comm] at hc
  exact MaximalIdealCongruence.mm_of_natCast_mul hi (first_unit_series_integral C V O dd Y μ) hc
end Formalism.L2.FormalSeriesBounds
