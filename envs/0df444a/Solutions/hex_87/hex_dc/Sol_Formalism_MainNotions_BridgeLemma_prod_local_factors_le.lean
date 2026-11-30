-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.prod_local_factors_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:34:50.926133+00:00
-- url     : https://prove2.me/submissions/514d1c43-59d2-4ece-856d-e13ea2894c42

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (k L b g0 g1 : ℝ) (fn : ℕ) (hb : b = Real.exp L) (h12 : 12 ≤ b) (hk : 1 ≤ k) (hfk : (fn : ℝ) ≤ k)
    (a12 : (k * b) ^ 8 ≤ g0) (a14 : (k * b) ^ 8 ≤ g1) :
    ((1 + 3 / g0) * (1 + 3 / g1)) ^ fn ≤ 1 + Real.exp (-(7 * L)) := by
  have hb0 : 0 < b := by
    rw [hb]
    exact Real.exp_pos L
  have hk0 : 0 < k := by linarith
  have hP : 0 < (k * b) ^ 8 := pow_pos (mul_pos hk0 hb0) 8
  have hg0 : 0 < g0 := lt_of_lt_of_le hP a12
  have hg1 : 0 < g1 := lt_of_lt_of_le hP a14
  have hx0 : 3 / g0 ≤ 3 / (k * b) ^ 8 := div_le_div_of_nonneg_left (by norm_num) hP a12
  have hx1 : 3 / g1 ≤ 3 / (k * b) ^ 8 := div_le_div_of_nonneg_left (by norm_num) hP a14
  have hx0' : 0 ≤ 3 / g0 := div_nonneg (by norm_num) hg0.le
  have hx1' : 0 ≤ 3 / g1 := div_nonneg (by norm_num) hg1.le
  have s1 : (1 + 3 / g0) * (1 + 3 / g1) ≤ Real.exp (3 / g0 + 3 / g1) := by
    rw [Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (3 / g0)])
      (by linarith [Real.add_one_le_exp (3 / g1)]) (by linarith) (Real.exp_pos _).le
  have s2 : ((1 + 3 / g0) * (1 + 3 / g1)) ^ fn ≤ Real.exp ((fn : ℝ) * (3 / g0 + 3 / g1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) s1 fn
  have hy0 : 0 ≤ (fn : ℝ) * (3 / g0 + 3 / g1) := mul_nonneg (Nat.cast_nonneg _) (add_nonneg hx0' hx1')
  have hy1 : (fn : ℝ) * (3 / g0 + 3 / g1) ≤ k * (3 / (k * b) ^ 8 + 3 / (k * b) ^ 8) :=
    mul_le_mul hfk (by linarith) (add_nonneg hx0' hx1') hk0.le
  have hz : Real.exp (-(7 * L)) * b ^ 7 = 1 := by
    rw [hb, ← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have hk7 : 1 ≤ k ^ 7 := one_le_pow₀ hk
  have hkb7 : 12 ≤ k ^ 7 * b := by
    have := mul_le_mul hk7 h12 (by norm_num) (by positivity : (0:ℝ) ≤ k ^ 7)
    linarith
  have hq : 12 * k ≤ Real.exp (-(7 * L)) * (k * b) ^ 8 := by
    have e : Real.exp (-(7 * L)) * (k * b) ^ 8 = (Real.exp (-(7 * L)) * b ^ 7) * (k * (k ^ 7 * b)) := by ring
    rw [e, hz, one_mul]
    have := mul_le_mul_of_nonneg_left hkb7 hk0.le
    linarith
  have hy2 : 2 * (k * (3 / (k * b) ^ 8 + 3 / (k * b) ^ 8)) ≤ Real.exp (-(7 * L)) := by
    rw [show 2 * (k * (3 / (k * b) ^ 8 + 3 / (k * b) ^ 8)) = 12 * k / (k * b) ^ 8 by ring, div_le_iff₀ hP]
    exact hq
  have hz1 : Real.exp (-(7 * L)) ≤ 1 := by
    have hb7 : 1 ≤ b ^ 7 := one_le_pow₀ (by linarith)
    have := mul_le_mul_of_nonneg_left hb7 (Real.exp_pos (-(7 * L))).le
    linarith
  have hyle1 : |(fn : ℝ) * (3 / g0 + 3 / g1)| ≤ 1 := by
    rw [abs_of_nonneg hy0]
    linarith
  have hexp := Real.abs_exp_sub_one_le hyle1
  rw [abs_of_nonneg hy0] at hexp
  have h3 := (abs_le.mp hexp).2
  linarith
end Formalism.MainNotions.BridgeLemma
