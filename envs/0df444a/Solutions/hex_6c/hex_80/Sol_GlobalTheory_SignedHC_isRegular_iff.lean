-- Prove2me | solution 1 for GlobalTheory.SignedHC.isRegular_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:21:14.911002+00:00
-- url     : https://prove2.me/submissions/f407e013-f4c3-49d0-af53-b1fda8551ae6

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_d2.hex_5e.Thm_GlobalTheory_SignedHC_IsRegular_eq_ofSign

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
namespace GlobalTheory.SignedHC
theorem _root_.solution {S : SPar} : IsRegular S ↔ ∃ E sg, S = ofSign E sg :=
  ⟨fun h => ⟨_, _, h.eq_ofSign⟩, by rintro ⟨E, sg, rfl⟩; exact isRegular_ofSign E sg⟩
end GlobalTheory.SignedHC
