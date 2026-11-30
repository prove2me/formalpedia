-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.std_num_nc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:35.87265+00:00
-- url     : https://prove2.me/submissions/353abb82-89a6-46e4-b759-0ebd2fbb7ee2

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (Cs Cl m n f L r3 : ℝ) (hm8 : 8 ≤ m) (hmn : m ≤ n) (hs : 128 * |Cs| ≤ m) (hCl : 8 ≤ Cl)
    (hf : 1 ≤ f) (hL : 1 ≤ L) (h30 : 0 ≤ r3) (h3 : r3 ≤ 2 * n) :
    Cs * m ^ ((9 : ℝ) / 2) * (r3 * n ^ 2 + n ^ 3) ≤ Cl * n ^ 19 * f ^ 5 * L := by
  have hCs0 := abs_nonneg Cs
  have hCs : Cs ≤ |Cs| := le_abs_self _
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 ≤ n := by linarith
  have hA0 : 0 ≤ m ^ ((9 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have hA : m ^ ((9 : ℝ) / 2) ≤ n ^ 5 := by
    calc m ^ ((9 : ℝ) / 2) ≤ m ^ (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = m ^ 5 := by norm_cast
      _ ≤ n ^ 5 := pow_le_pow_left₀ (by linarith) hmn 5
  have hB0 : 0 ≤ r3 * n ^ 2 + n ^ 3 := by positivity
  have hB : r3 * n ^ 2 + n ^ 3 ≤ 3 * n ^ 3 := by
    have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ n ^ 2)
    have e : 2 * n * n ^ 2 = 2 * n ^ 3 := by ring
    linarith
  have hC : Cs ≤ n / 128 := by linarith
  have hC0 : (0 : ℝ) ≤ n / 128 := by positivity
  have s1 : Cs * m ^ ((9 : ℝ) / 2) ≤ n / 128 * n ^ 5 :=
    le_trans (mul_le_mul_of_nonneg_right hC hA0) (mul_le_mul_of_nonneg_left hA hC0)
  have s2 : Cs * m ^ ((9 : ℝ) / 2) * (r3 * n ^ 2 + n ^ 3) ≤ n / 128 * n ^ 5 * (3 * n ^ 3) :=
    le_trans (mul_le_mul_of_nonneg_right s1 hB0) (mul_le_mul_of_nonneg_left hB (by positivity))
  have s3 : n / 128 * n ^ 5 * (3 * n ^ 3) ≤ n ^ 9 := by
    have : (0 : ℝ) ≤ n ^ 9 := by positivity
    have e : n / 128 * n ^ 5 * (3 * n ^ 3) = 3 / 128 * n ^ 9 := by ring
    rw [e]; linarith
  have s4 : n ^ 9 ≤ n ^ 19 := pow_le_pow_right₀ hn1 (by norm_num)
  have a1 : n ^ 19 ≤ Cl * n ^ 19 := le_mul_of_one_le_left (by positivity) (by linarith)
  have a2 : Cl * n ^ 19 ≤ Cl * n ^ 19 * f ^ 5 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hf)
  have a3 : Cl * n ^ 19 * f ^ 5 ≤ Cl * n ^ 19 * f ^ 5 * L :=
    le_mul_of_one_le_right (by positivity) hL
  linarith
end Formalism.MainNotions.BridgeLemma
