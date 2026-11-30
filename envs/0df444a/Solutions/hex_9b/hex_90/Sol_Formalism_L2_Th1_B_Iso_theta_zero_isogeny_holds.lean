-- Prove2me | solution 1 for Formalism.L2.Th1.B.Iso.theta_zero_isogeny_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:12:01.918284+00:00
-- url     : https://prove2.me/submissions/87ea1f15-786d-4cfa-9131-53c42069605b

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_9e.hex_04.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementI
import Definitions.hex_19.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LinearCoeffLogShiftedWeierstrass
import Theorems.hex_6b.hex_15.Thm_Formalism_L2_Th1_B_Iso_dz_rescale
import Theorems.hex_90.hex_3b.Thm_Formalism_L2_Th1_B_Iso_second_derivative_rescale
import Theorems.hex_37.hex_6c.Thm_P2M_Formalism_L2_Th1_B_Iso_rescale_C__552e7d8a59d7
import Theorems.hex_67.hex_02.Thm_Formalism_L2_Th1_B_Iso_dz_nsmul
import Theorems.hex_2c.hex_db.Thm_Formalism_L2_Th1_B_Iso_second_derivative_nsmul
import Theorems.hex_9b.hex_14.Thm_Formalism_L2_Th1_B_Iso_fExp_nsmul
import Theorems.hex_9d.hex_36.Thm_Formalism_L2_Th1_B_Iso_fExp_sum
import Theorems.hex_40.hex_84.Thm_Formalism_L2_Th1_B_Iso_second_derivative_formal_log
import Theorems.hex_e1.hex_b8.Thm_Formalism_L2_Th1_B_Iso_constantCoeff_wpShift
import Theorems.hex_29.hex_d1.Thm_Formalism_L2_Th1_B_Iso_dz_X_sq
import Theorems.hex_86.hex_f7.Thm_Formalism_L2_Th1_B_Iso_linear_coeff_log_shifted_weierstrass
import Theorems.hex_a9.hex_b4.Thm_Formalism_L2_Th1_B_Iso_second_log_derivative_two_isogeny
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_21.hex_25.Thm_Formalism_L2_Th1_B_Ph_constantCoeff_sig1S
import Theorems.hex_5d.hex_5c.Thm_Formalism_L2_Th1_B_Sq_constantCoeff_sig1S
import Theorems.hex_c8.hex_b6.Thm_Formalism_L2_Th1_B_Sq_rescale_fExp
import Theorems.hex_2b.hex_1d.Thm_Formalism_L2_Th1_B_constantCoeff_fLog
import Theorems.hex_74.hex_e9.Thm_Formalism_L2_Th1_B_constantCoeff_prim
import Theorems.hex_70.hex_ad.Thm_Formalism_L2_Th1_B_dz_C
import Theorems.hex_ce.hex_87.Thm_Formalism_L2_Th1_B_dz_X
import Theorems.hex_90.hex_82.Thm_Formalism_L2_Th1_B_dz_add
import Theorems.hex_0f.hex_a6.Thm_Formalism_L2_Th1_B_dz_mul
import Theorems.hex_4e.hex_08.Thm_Formalism_L2_Th1_B_dz_neg
import Theorems.hex_a9.hex_49.Thm_Formalism_L2_Th1_B_dz_prim
import Theorems.hex_26.hex_2f.Thm_Formalism_L2_Th1_B_dz_sub
import Theorems.hex_43.hex_a7.Thm_Formalism_L2_Th1_B_fExp_add
import Theorems.hex_69.hex_42.Thm_Formalism_L2_Th1_B_fExp_fLog
import Theorems.hex_1b.hex_bd.Thm_P2M_Formalism_L2_Th1_A_WpSh_rescale_C__e9f3bb5ac876
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Iso
open PowerSeries
open Formalism.L2.Th1.C (wpShift HasSecondLogDeriv)
variable {K : Type} [Field K] [CharZero K]
namespace Formalism.L2.Th1.B.Iso
theorem _root_.solution : Th0Isogeny := by
  intro K _ _ g2 g3 s2 c0 xT al S P ι _ c wp wm hP he hF hS
  obtain ⟨hF1, hF2⟩ := hF
  have hD := second_log_derivative_two_isogeny g2 g3 (xT + c0) P hP he
  unfold thTw thZ sigma1
  generalize xT + c0 = e1 at *
  generalize 3 * e1 ^ 2 - g2 / 4 = kap at *
  generalize wOf e1 P = w at *
  set n : ℕ := Fintype.card ι with hn
  have hS1 : constantCoeff (sigmaOneSeries e1 kap w) = 0 := Sq.constantCoeff_sig1S _ _ _
  have hq : constantCoeff (-(C (s2 / 2) * X ^ 2) : PowerSeries K) = 0 := by simp
  rw [← fExp_add hS1 hq]
  set abelian₂ : PowerSeries K := sigmaOneSeries e1 kap w + -(C (s2 / 2) * X ^ 2) with hLam
  have hL0 : constantCoeff abelian₂ = 0 := by rw [hLam, map_add, hS1, hq, add_zero]
  have hL1 : dz abelian₂ = -prim (C e1 + C kap * w) - C s2 * X := by
    have c3 : 2 * C (s2 / 2) = (C s2 : PowerSeries K) := by
      rw [← map_ofNat (C (R := K)) 2, ← map_mul]; congr 1; ring
    rw [hLam, sigmaOneSeries]
    simp only [dz_add, dz_neg, dz_prim, dz_mul, dz_C, dz_X_sq]
    linear_combination (-X : PowerSeries K) * c3
  have hL2 : dz (dz abelian₂) = -(C e1 + C kap * w) - C s2 := by
    rw [hL1]
    simp only [dz_sub, dz_neg, dz_prim, dz_mul, dz_C, dz_X]
    ring
  have hL1c : constantCoeff (dz abelian₂) = 0 := by
    rw [hL1]; simp [constantCoeff_prim]
  have hR0 : constantCoeff (rescale al abelian₂) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply, hL0,
      mul_zero]
  have hZ1 : ∀ a : K, constantCoeff (wpShift P a) = 1 := constantCoeff_wpShift P
  have hZl : ∀ a : K, constantCoeff (fLog (wpShift P a)) = 0 := fun a => constantCoeff_fLog (hZ1 a)
  clear_value abelian₂
  have key : rescale al abelian₂ + n • fLog (wpShift P e1) =
      (2 * n) • abelian₂ + ∑ Q, fLog (wpShift P (c Q)) := by
    refine derivative.ext (derivative.ext ?_ ?_) ?_
    · show dz (dz _) = dz (dz _)
      have hsum : dz (dz (∑ Q, fLog (wpShift P (c Q)))) = ∑ Q, (2 * P - wp Q - wm Q) := by
        rw [dz, dz, map_sum, map_sum]
        exact Finset.sum_congr rfl fun Q _ => second_derivative_formal_log (hZ1 _) (hF1 Q)
      have hsum2 : ∑ Q, (2 * P - wp Q - wm Q) =
          (n : PowerSeries K) * (2 * P) - ∑ Q, (wp Q + wm Q) := by
        have : ∀ Q, 2 * P - wp Q - wm Q = 2 * P - (wp Q + wm Q) := fun Q => by ring
        rw [Finset.sum_congr rfl fun Q _ => this Q, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
      have hSC : C (al ^ 2) * C s2 - 2 * (n : PowerSeries K) * C s2 = C S := by
        rw [← hS, ← map_natCast (C (R := K)) n, ← map_ofNat (C (R := K)) 2]
        simp only [← map_mul, ← map_sub]
        congr 1; ring
      rw [dz_add, dz_add, dz_add, dz_add, hsum, hsum2, second_derivative_rescale, hL2, second_derivative_nsmul, second_derivative_nsmul, hL2,
        second_derivative_formal_log (hZ1 _) hD, map_sub, map_neg, rescale_C', nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      linear_combination (-1 : PowerSeries K) * hF2 - hSC
    · show constantCoeff (dz _) = constantCoeff (dz _)
      have hsum : constantCoeff (dz (∑ Q, fLog (wpShift P (c Q)))) = 0 := by
        rw [dz, map_sum, map_sum]
        exact Finset.sum_eq_zero fun Q _ => linear_coeff_log_shifted_weierstrass P _
      have hr : constantCoeff (rescale al (dz abelian₂)) = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
          hL1c, mul_zero]
      rw [dz_add, dz_add, map_add, map_add, hsum, dz_rescale, map_mul, hr, dz_nsmul, dz_nsmul,
        map_nsmul, map_nsmul, linear_coeff_log_shifted_weierstrass, hL1c]
      simp
    · rw [map_add, map_add, hR0, map_nsmul, map_nsmul, hZl, hL0, map_sum,
        Finset.sum_eq_zero fun Q _ => hZl _]
      simp
  rw [Sq.rescale_fExp al hL0]
  have e1' : wpShift P e1 ^ n = fExp (n • fLog (wpShift P e1)) := by
    rw [fExp_nsmul (hZl _), fExp_fLog (hZ1 _)]
  have e2' : ∏ Q, wpShift P (c Q) = fExp (∑ Q, fLog (wpShift P (c Q))) := by
    rw [fExp_sum _ _ (fun Q => hZl _)]
    exact Finset.prod_congr rfl fun Q _ => (fExp_fLog (hZ1 _)).symm
  have hn0 : constantCoeff (n • fLog (wpShift P e1)) = 0 := by rw [map_nsmul, hZl, smul_zero]
  have hn1 : constantCoeff ((2 * n) • abelian₂) = 0 := by rw [map_nsmul, hL0, smul_zero]
  have hn2 : constantCoeff (∑ Q, fLog (wpShift P (c Q))) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun Q _ => hZl _
  rw [e1', e2', ← fExp_nsmul hL0, ← fExp_add hR0 hn0, ← fExp_add hn1 hn2, key]
end Formalism.L2.Th1.B.Iso
