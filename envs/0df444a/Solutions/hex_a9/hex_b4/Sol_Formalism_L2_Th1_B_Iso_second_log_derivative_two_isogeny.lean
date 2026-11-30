-- Prove2me | solution 1 for Formalism.L2.Th1.B.Iso.second_log_derivative_two_isogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:46:30.505536+00:00
-- url     : https://prove2.me/submissions/23ecac04-e4d5-4a21-8fe9-86ab8e5fd852

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_9e.hex_04.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementI
import Definitions.hex_19.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LinearCoeffLogShiftedWeierstrass
import Theorems.hex_29.hex_d1.Thm_Formalism_L2_Th1_B_Iso_dz_X_sq
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_70.hex_ad.Thm_Formalism_L2_Th1_B_dz_C
import Theorems.hex_ce.hex_87.Thm_Formalism_L2_Th1_B_dz_X
import Theorems.hex_90.hex_82.Thm_Formalism_L2_Th1_B_dz_add
import Theorems.hex_0f.hex_a6.Thm_Formalism_L2_Th1_B_dz_mul
import Theorems.hex_c0.hex_eb.Thm_Formalism_L2_Th1_B_dz_one
import Theorems.hex_26.hex_2f.Thm_Formalism_L2_Th1_B_dz_sub
import Theorems.hex_29.hex_ef.Thm_Formalism_L2_Th1_B_dz_two
import Theorems.hex_21.hex_63.Thm_Formalism_L2_Th1_B_weierstrassReducedEquations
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
theorem _root_.solution (g2 g3 e1 : K) (P : PowerSeries K) (hP : IsWp g2 g3 P)
    (he : 4 * e1 ^ 3 - g2 * e1 - g3 = 0) :
    HasSecondLogDeriv (wpShift P e1) (2 * P - 2 * (C e1 + C (3 * e1 ^ 2 - g2 / 4) * wOf e1 P)) := by
  obtain ⟨hF1, hF2⟩ := weierstrassReducedEquations K g2 g3 P hP
  have hZW : wpShift P e1 = 1 + X ^ 2 * P - C e1 * X ^ 2 := by rw [wpShift]; ring
  rw [hZW]
  set Ze : PowerSeries K := 1 + X ^ 2 * P - C e1 * X ^ 2 with hZe
  have hZ0 : constantCoeff Ze = 1 := by simp [hZe]
  have hZ0' : constantCoeff Ze ≠ 0 := by rw [hZ0]; exact one_ne_zero
  have hw : wOf e1 P * Ze = X ^ 2 := by
    unfold wOf
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hZ0', mul_one]
  have e2 : dz ((X : PowerSeries K) ^ 2) = 2 * X := dz_X_sq
  have hZ1 : dz Ze = X ^ 2 * dz P + P * (2 * X) - C e1 * (2 * X) := by
    rw [hZe]; simp only [dz_sub, dz_add, dz_mul, dz_one, dz_C, e2]; ring
  have hZ2 : dz (dz Ze) = X ^ 2 * dz (dz P) + 4 * X * dz P + 2 * P - 2 * C e1 := by
    rw [hZ1]; simp only [dz_sub, dz_add, dz_mul, dz_two, dz_X, dz_C, e2]; ring
  have c2 : 2 * (C (3 * e1 ^ 2 - g2 / 4) : PowerSeries K) = 6 * C e1 ^ 2 - C (g2 / 2) := by
    simp only [← map_ofNat (C (R := K)), ← map_mul, ← map_pow, ← map_sub]; congr 1; ring
  have c3 : 2 * C (g2 / 2) = (C g2 : PowerSeries K) := by
    rw [← map_ofNat (C (R := K)) 2, ← map_mul]; congr 1; ring
  have he' : 4 * (C e1 : PowerSeries K) ^ 3 - C g2 * C e1 - C g3 = 0 := by
    simp only [← map_ofNat (C (R := K)), ← map_mul, ← map_pow, ← map_sub]; rw [he, map_zero]
  generalize 3 * e1 ^ 2 - g2 / 4 = kap at c2 ⊢
  have hB : Ze * dz (dz Ze) - dz Ze ^ 2 =
      (2 * P - 2 * C e1) * Ze ^ 2 - 2 * C kap * X ^ 2 * Ze := by
    rw [hZ2, hZ1, hZe]
    linear_combination (-1 : PowerSeries K) * hF1 + (1 + X ^ 2 * P - C e1 * X ^ 2) * hF2 -
      X ^ 4 * he' + X ^ 2 * (1 + X ^ 2 * P - C e1 * X ^ 2) * c2 -
      X ^ 2 * (1 + X ^ 2 * P - C e1 * X ^ 2) * c3
  show dz (dz Ze) * Ze - dz Ze ^ 2 = _
  linear_combination hB + 2 * C kap * Ze * hw
end Formalism.L2.Th1.B.Iso
