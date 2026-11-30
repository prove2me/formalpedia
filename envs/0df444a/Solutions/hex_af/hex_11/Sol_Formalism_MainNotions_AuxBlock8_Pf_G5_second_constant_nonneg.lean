-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.second_constant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:23:01.1917+00:00
-- url     : https://prove2.me/submissions/9e1a892f-fd8d-4fef-9142-5609f89e5eea

import Definitions.hex_2f.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_DfcHigh
import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Theorems.hex_49.hex_12.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_k_ge
import Theorems.hex_c3.hex_10.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_logx_nonneg
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_ef.hex_7d.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_b__nonneg_2c11c2965f91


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
theorem _root_.solution (L : SizeData₂ D) (C : ℝ) (hC : 0 ≤ C) : 0 ≤ c2 L C := by
  unfold c2
  have hk := k_ge D
  have hx := sc_x_pos L.sc
  have ha := sc_one_lt_a L.sc
  have hlx := logx_nonneg L.sc
  have hb' := sc_b'_nonneg L.sc
  have h1 : 0 ≤ C * (rG L.sc : ℝ) * L.sc.b' * Real.log L.sc.x :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) hb') hlx
  have h2 : 0 ≤ C * Real.log L.sc.x * (L.sc.a * ((((D.R.k : ℝ) * L.sc.x ^ Scale.A) ^ 4)⁻¹)) :=
    mul_nonneg (mul_nonneg hC hlx) (mul_nonneg (by linarith) (by positivity))
  linarith
end Formalism.MainNotions.AuxBlock8.Pf.G5
