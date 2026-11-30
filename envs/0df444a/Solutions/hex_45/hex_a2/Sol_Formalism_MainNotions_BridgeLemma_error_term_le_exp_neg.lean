-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.error_term_le_exp_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:34:42.544636+00:00
-- url     : https://prove2.me/submissions/0cd4367b-5659-4eb6-b2ef-731b145ffcf8

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters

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
theorem _root_.solution (k f L r Ce b : ℝ) (hb : b = Real.exp L) (hCe : 0 ≤ Ce) (hCb : 8 * Ce ≤ b) (hkL : 512 * L ≤ k)
    (hfk : f ≤ k) (hf : 2 ≤ f) (hL : 1 < L) (e2 : (2 : ℝ) ^ (-(k - 2 * r - 5)) ≤ Real.exp (-(k / 2))) :
    Ce * (f * (2 : ℝ) ^ (2 - (k - 2 * r - 3))) ≤ Real.exp (-(7 * L)) := by
  have hk0 : 0 ≤ k := by linarith
  have hf0 : 0 ≤ f := by linarith
  have hexp : (2:ℝ) ^ (2 - (k - 2 * r - 3)) = (2:ℝ) ^ (-(k - 2 * r - 5)) := by
    congr 1
    ring
  rw [hexp]
  have hb0 : 0 ≤ b / 8 := by
    rw [hb]
    positivity
  have s1 : Ce * (f * (2:ℝ) ^ (-(k - 2 * r - 5))) ≤ (b / 8) * (k * Real.exp (-(k / 2))) :=
    mul_le_mul (by linarith) (mul_le_mul hfk e2 (Real.rpow_nonneg (by norm_num) _) hk0)
      (mul_nonneg hf0 (Real.rpow_nonneg (by norm_num) _)) hb0
  have s2 : Real.exp L / 8 * (k * Real.exp (-(k / 2))) ≤ Real.exp (-(7 * L)) := by
    have h1 : k / 8 ≤ Real.exp (k / 2 - 8 * L) := by
      have := Real.add_one_le_exp (k / 2 - 8 * L)
      linarith
    have h2 : Real.exp (-(7 * L)) = Real.exp (k / 2 - 8 * L) * (Real.exp L * Real.exp (-(k / 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [h2]
    have h3 : 0 ≤ Real.exp L * Real.exp (-(k / 2)) := by positivity
    calc Real.exp L / 8 * (k * Real.exp (-(k / 2))) = k / 8 * (Real.exp L * Real.exp (-(k / 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 h3
  rw [hb] at s1
  linarith
end Formalism.MainNotions.BridgeLemma
