-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.nongeneric_factor_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:36:45.129269+00:00
-- url     : https://prove2.me/submissions/ea0f9366-a7ad-43c0-886b-1856a0a8b6b0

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
theorem _root_.solution (k m f L r CN cN b : ℝ) (hb : b = Real.exp L) (h2b : 2 ≤ b) (hkL : 512 * L ≤ k) (hf : 2 ≤ f)
    (hL : 1 < L) (hc : 1 ≤ cN * Real.log k) (e2 : (2 : ℝ) ^ (-(k - 2 * r - 5)) ≤ Real.exp (-(k / 2)))
    (hCNM : CN * (m ^ 5 * f * L) ≤ k / 8) :
    Real.exp (-(cN * k * f * Real.log k)) + (2 : ℝ) ^ (-(k - 2 * r - 5)) * Real.exp (CN * m ^ 5 * f * L) ≤
      Real.exp (-(7 * L)) ^ 3 := by
  have hk0 : 0 ≤ k := by linarith
  have hkf : 0 ≤ k * f := mul_nonneg hk0 (by linarith)
  have t1 : Real.exp (-(cN * k * f * Real.log k)) ≤ Real.exp (-(192 * L)) := by
    apply Real.exp_le_exp.mpr
    have e : cN * k * f * Real.log k = (cN * Real.log k) * (k * f) := by ring
    have h1 := mul_le_mul_of_nonneg_right hc hkf
    have h2 := mul_le_mul_of_nonneg_left hf hk0
    rw [e]
    linarith
  have t2 : (2:ℝ) ^ (-(k - 2 * r - 5)) * Real.exp (CN * m ^ 5 * f * L) ≤ Real.exp (-(192 * L)) := by
    calc (2:ℝ) ^ (-(k - 2 * r - 5)) * Real.exp (CN * m ^ 5 * f * L)
        ≤ Real.exp (-(k / 2)) * Real.exp (CN * m ^ 5 * f * L) :=
          mul_le_mul_of_nonneg_right e2 (Real.exp_pos _).le
      _ = Real.exp (-(k / 2) + CN * m ^ 5 * f * L) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(192 * L)) := by
          apply Real.exp_le_exp.mpr
          have e : CN * m ^ 5 * f * L = CN * (m ^ 5 * f * L) := by ring
          rw [e]
          linarith
  have t3 : 2 * Real.exp (-(192 * L)) ≤ Real.exp (-(7 * L)) ^ 3 := by
    have h1 : (2:ℝ) ≤ Real.exp (171 * L) := by
      have := Real.add_one_le_exp (171 * L)
      linarith
    have h2 : Real.exp (-(7 * L)) ^ 3 = Real.exp (171 * L) * Real.exp (-(192 * L)) := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  linarith
end Formalism.MainNotions.BridgeLemma
