-- Prove2me | solution 1 for GlobalTheory.EX.HostVal.split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:04:30.016052+00:00
-- url     : https://prove2.me/submissions/66762ed4-4f3a-4013-b167-15db4aaf9d75

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Theorems.hex_68.hex_63.Thm_GlobalTheory_EX_PairWin_rpow_ez_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab NumberField
open GlobalTheory.EX.HostVal
variable {s : Scale} {C8 : ℝ} {R : Ranks} {H : Host R}
namespace GlobalTheory.EX.HostVal
theorem _root_.solution (h : HostVal s C8 H) (p : ℕ) (hp : p.Prime) (hle : (p : ℝ) ≤ s.x ^ (s.ez / 5)) :
    GlobalTheoryTheory.kronSym (-(H.d : ℤ)) p = 1 := by
  obtain ⟨Y, hY, hr⟩ := h.1
  exact hr.2.2.2.2.2.2.2.2.2.1 p hp (hle.trans (hY.rpow_ez_le (by norm_num)))
end GlobalTheory.EX.HostVal
