-- Prove2me | solution 1 for GlobalTheory.SignedHC.strictAnti_descEnum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:36:24.697275+00:00
-- url     : https://prove2.me/submissions/23d3e121-1477-4630-a8ea-742c9e5c9677

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum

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
theorem _root_.solution {n : ℕ} (E : Finset ℚ) (h : E.card = n) : StrictAnti (descEnum E h) :=
  fun _ _ hab => (E.orderEmbOfFin h).strictMono (Fin.rev_lt_rev.2 hab)
end GlobalTheory.SignedHC
