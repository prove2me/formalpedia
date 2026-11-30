-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.fl_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:26:01.662419+00:00
-- url     : https://prove2.me/submissions/3c743c0c-bdef-44f4-af52-655d03c43a8a

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_16.hex_18.Thm_Formalism_MainNotions_AuxBlock8_Pf_logb_facts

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
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (s : Scale) (C : ℝ) (hC : 0 ≤ C) (p : ℕ) (hp : p.Prime) : 0 ≤ fl D s C p := by
  have h := (logb_facts s p hp).1
  have hf : (0 : ℝ) ≤ (D.R.f : ℝ) := by positivity
  unfold fl
  have h1 : 0 ≤ C * (D.R.f : ℝ) * Nm D ^ 2 * Real.logb p s.a :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hf) (sq_nonneg _)) h
  have h2 : 0 ≤ C * (D.R.f : ℝ) * Real.logb p s.a ^ 2 := mul_nonneg (mul_nonneg hC hf) (sq_nonneg _)
  linarith
end Formalism.MainNotions.AuxBlock8.Pf
