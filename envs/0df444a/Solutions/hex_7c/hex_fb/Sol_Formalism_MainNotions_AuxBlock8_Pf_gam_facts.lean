-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.gam_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:10:41.940932+00:00
-- url     : https://prove2.me/submissions/f5db0d3c-fd64-4897-a32e-51daf1fd1c63

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (p : ℕ) (hp : p.Prime) : 0 ≤ gam p ∧ gam p ≤ 4 / 3 * (1 / p) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have hden : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  unfold gam
  constructor
  · exact div_nonneg hp0.le hden.le
  · rw [div_le_iff₀ hden]
    have e : 4 / 3 * (1 / (p : ℝ)) * ((p : ℝ) ^ 2 - 1) = (4 * ((p : ℝ) ^ 2 - 1) / 3) / (p : ℝ) := by ring
    rw [e, le_div_iff₀ hp0]
    nlinarith
end Formalism.MainNotions.AuxBlock8.Pf
