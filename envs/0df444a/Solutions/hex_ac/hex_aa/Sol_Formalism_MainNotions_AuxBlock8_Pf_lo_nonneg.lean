-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.lo_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:28:52.241106+00:00
-- url     : https://prove2.me/submissions/b03d8751-a275-4ad8-81fc-dae15992ffac

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_8a.hex_3b.Thm_Formalism_MainNotions_AuxBlock8_Pf_basics
import Theorems.hex_16.hex_18.Thm_Formalism_MainNotions_AuxBlock8_Pf_logb_facts
import Theorems.hex_cd.hex_9b.Thm_Formalism_MainNotions_AuxBlock8_Pf_lo_ge_cp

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
theorem _root_.solution (P : ParameterChoice' D L) (K : Consts) (hK : K.Nonneg) (Ce C bo : ℝ) (hN : GainBoundConstants K Ce C bo) (p : ℕ)
    (hp : p.Prime) : 0 ≤ lo K L C bo p := by
  obtain ⟨_, hlg2, _⟩ := logb_facts L.sc p hp
  obtain ⟨_, _, hSc, _⟩ := basics P
  have hcG : 0 ≤ cG L := by unfold cG; linarith
  exact le_trans (mul_nonneg (mul_nonneg (by norm_num) hcG) hlg2) (lo_ge_cp P K hK Ce C bo hN p hp)
end Formalism.MainNotions.AuxBlock8.Pf
