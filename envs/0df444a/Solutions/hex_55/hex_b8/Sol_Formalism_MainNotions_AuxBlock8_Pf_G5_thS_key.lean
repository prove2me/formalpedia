-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.thS_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:22:47.384874+00:00
-- url     : https://prove2.me/submissions/52e213be-712d-4aa0-85dd-b0b14c784978

import Definitions.hex_85.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSums
import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
import Theorems.hex_55.hex_2a.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Sc_facts
import Theorems.hex_5a.hex_8d.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_thW_bounds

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
theorem _root_.solution (P : ParameterChoice' D L) :
    L.sc.w'' D.R.n * (1 + thW D L.sc) ≤ (L.sc.w'' D.R.n - L.Sc) * (1 + thS L) := by
  obtain ⟨h100, h5⟩ := Sc_facts P
  have hθ := thW_bounds D L.sc
  have hW : 0 < L.sc.w'' D.R.n := by linarith
  have hSc : 0 ≤ L.Sc := by linarith
  have hq : 3 * L.Sc / L.sc.w'' D.R.n * L.sc.w'' D.R.n = 3 * L.Sc := div_mul_cancel₀ _ hW.ne'
  have hq1 : 3 * L.Sc / L.sc.w'' D.R.n ≤ 3 / 5 := by
    rw [div_le_iff₀ hW]
    linarith
  unfold thS
  nlinarith [mul_le_mul_of_nonneg_left hθ.2 hSc, mul_le_mul_of_nonneg_left hq1 hSc]
end Formalism.MainNotions.AuxBlock8.Pf.G5
