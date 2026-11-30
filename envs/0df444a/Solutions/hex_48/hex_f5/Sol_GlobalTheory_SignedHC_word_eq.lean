-- Prove2me | solution 1 for GlobalTheory.SignedHC.word_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:26:27.232898+00:00
-- url     : https://prove2.me/submissions/2dd046e6-63f7-4654-8e0c-09eb199af4db

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_76.hex_f9.Thm_GlobalTheory_SignedHC_descList_eq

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
theorem _root_.solution {S T : SPar} {L : List ℚ} (hL : L.Pairwise (· > ·)) (h : L.toFinset = entries S ∪ entries T) :
    word S T = L.map (letter S T) := by
  rw [word, descList_eq hL h]
end GlobalTheory.SignedHC
