-- Prove2me | solution 1 for GlobalTheory.SignedHC.FarFrom.disjoint_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:18:01.45046+00:00
-- url     : https://prove2.me/submissions/a84b8a2c-6f60-46de-b726-95953977d57e

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_f1.hex_0e.Thm_GlobalTheory_SignedHC_abs_sub_le_of_mem_block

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
namespace FarFrom
theorem _root_.solution {c : ℚ} {t : ℕ} {S : SPar} (h : FarFrom c (((t : ℚ) + 1) / 2) S) :
    Disjoint (entries S) (TPar.block c t) := by
  refine disjoint_left.2 fun x hx hb => ?_
  have := h x hx
  have := abs_sub_le_of_mem_block hb
  linarith
end FarFrom
end GlobalTheory.SignedHC
