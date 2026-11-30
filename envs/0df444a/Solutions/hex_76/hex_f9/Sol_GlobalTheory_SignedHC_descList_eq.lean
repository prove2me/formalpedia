-- Prove2me | solution 1 for GlobalTheory.SignedHC.descList_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:16:33.704598+00:00
-- url     : https://prove2.me/submissions/2af30e1b-ef14-45e9-ae78-726fa2ebd355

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
theorem _root_.solution {E : Finset ℚ} {L : List ℚ} (hL : L.Pairwise (· > ·)) (h : L.toFinset = E) : descList E = L := by
  subst h
  exact (List.toFinset_sort (· ≥ ·) (hL.imp fun h => ne_of_gt h)).2 (hL.imp fun h => le_of_lt h)
end GlobalTheory.SignedHC
