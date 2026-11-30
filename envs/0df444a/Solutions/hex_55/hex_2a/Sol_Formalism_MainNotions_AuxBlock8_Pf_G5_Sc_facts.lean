-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.Sc_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:59:17.258258+00:00
-- url     : https://prove2.me/submissions/a3ac1ec0-a343-4afc-bd2c-862efad39bcb

import Definitions.hex_85.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSums
import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (P : ParameterChoice' D L) : 100 ≤ L.Sc ∧ 5 * L.Sc ≤ L.sc.w'' D.R.n := by
  have hk : (5 : ℝ) ≤ (D.R.k : ℝ) := by
    have h1 := D.R.m_add_three_le_k
    have h2 := D.R.two_le_m
    have h3 : 5 ≤ D.R.k := by omega
    exact_mod_cast h3
  have hm : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hD := P.Del_ge.2.2.2
  have hN : D.R.k ≤ D.R.N D.R.m := by
    unfold Ranks.N
    exact Nat.le_add_right _ _
  have hNr : (D.R.k : ℝ) ≤ (D.R.N D.R.m : ℝ) := by exact_mod_cast hN
  have hm10 : (1024 : ℝ) ≤ (D.R.m : ℝ) ^ 10 := by
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ (D.R.m : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hm 10
  have hprod : (5 : ℝ) * 1024 ≤ (D.R.N D.R.m : ℝ) * (D.R.m : ℝ) ^ 10 :=
    mul_le_mul (by linarith) hm10 (by norm_num) (by linarith)
  have hDel : (5120 : ℝ) ≤ (D.s.Del : ℝ) := by linarith
  have hkD := mul_le_mul hk hDel (by norm_num) (by linarith)
  have hSc := L.Sc_eq
  have hSc0 : 0 ≤ L.Sc := by
    rw [hSc]
    nlinarith
  constructor
  · rw [hSc]
    nlinarith
  · have h1 := P.kS_le
    nlinarith [mul_le_mul_of_nonneg_right hk hSc0]
end Formalism.MainNotions.AuxBlock8.Pf.G5
