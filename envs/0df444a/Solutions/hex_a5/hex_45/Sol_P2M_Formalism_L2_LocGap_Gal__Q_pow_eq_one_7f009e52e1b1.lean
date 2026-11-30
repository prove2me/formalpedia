-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal__Q_pow_eq_one_7f009e52e1b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:16:43.726938+00:00
-- url     : https://prove2.me/submissions/8337e18f-6830-4880-99bc-a1dd1b56a34d

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_fa.hex_4c.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormSubToZModPowVal
import Theorems.hex_21.hex_4f.Thm_P2M_Formalism_L2_LocGap_Gal__Q_zero_26f1284fed08
import Theorems.hex_08.hex_e9.Thm_P2M_Formalism_L2_LocGap_Gal__Q_pow_726caf879bd4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (l : ℕ) [Fact l.Prime]
variable {l}
variable (l)
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (m : ℕ) : ζQ l m ^ (l ^ m) = 1 := by
  have h := ζQ_pow l 0 m
  rw [zero_add, ζQ_zero] at h
  exact h
end Formalism.L2.LocGap.Gal
