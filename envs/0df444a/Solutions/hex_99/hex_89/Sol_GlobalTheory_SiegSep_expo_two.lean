-- Prove2me | solution 1 for GlobalTheory.SiegSep.expo_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:23:14.391084+00:00
-- url     : https://prove2.me/submissions/4dc3d2c7-275c-4bcc-b418-444cc9542a86

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_bd.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVector
import Definitions.hex_23.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleOfSl2Action
import Definitions.hex_f4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvarianceImpliesCongruence
import Theorems.hex_bb.hex_b7.Thm_GlobalTheory_SiegSep_sum_sub
import Theorems.hex_f8.hex_25.Thm_GlobalTheory_Sieg_Per_expo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.SiegSep
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ
namespace GlobalTheory.SiegSep
theorem _root_.solution (t M a : ℕ) (hM : 0 < M) (ha : a < M) :
    2 * expo (1 + t * M) M a =
      2 * ((M * (((1 + t * M) ^ 2 - 1) / 12) : ℕ) : ℤ) + t * (2 + t * M) * (a * a - M * a) := by
  have hdiv : (1 + t * M) * a / M = t * a := by
    rw [show (1 + t * M) * a = a + M * (t * a) by ring, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt ha, zero_add]
  have hkk : 2 * kk (1 + t * M) = ((1 + t * M : ℕ) : ℤ) - ((1 + t * M : ℕ) : ℤ) ^ 2 := by
    unfold kk
    apply Int.mul_ediv_cancel'
    have : ((1 + t * M : ℕ) : ℤ) - ((1 + t * M : ℕ) : ℤ) ^ 2 =
        -((((1 + t * M : ℕ) : ℤ) - 1) * ((((1 + t * M : ℕ) : ℤ) - 1) + 1)) := by ring
    rw [this]
    exact (Int.even_mul_succ_self _).neg.two_dvd
  have hS := sum_sub M ((1 + t * M) * a) (t * a)
    (by rw [show (1 + t * M) * a = a + M * (t * a) by ring]; nlinarith)
  unfold expo
  rw [hdiv]
  push_cast at hS hkk ⊢
  linear_combination (a : ℤ) * hkk + hS
end GlobalTheory.SiegSep
